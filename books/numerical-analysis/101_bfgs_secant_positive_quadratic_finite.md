# 第一百零一章 BFGS 拟 Newton 更新的正定割线、逆公式与二次有限终止

在高维平滑优化中，Newton 法的精确 Hessian 可能难以构造或因求解线性方程代价过大而不宜反复使用。拟 Newton 法试图从相邻迭代点的梯度差推断曲率：要求近似 Hessian 在刚刚走过的方向上精确满足一个割线条件，同时保持搜索方向的下降性质。本章首先验证 BFGS 的秩二更新如何做到这两件事，然后给出避免每步直接求逆的等价公式和行列式身份，最后证明正定二次函数在精确算术及精确线搜索下的有限步终止。

## 101.1 割线条件与正定性

设 $f:\mathbb R^d\to\mathbb R$ 可微，当前 $x$ 的梯度为 $g$，选对称正定矩阵 $B$ 表示 Hessian 的近似。若 $g\ne0$，定义搜索方向 $p=-B^{-1}g$，于是 $g^Tp=-g^TB^{-1}g<0$。选步长 $\alpha>0$，得到新位置 $x_+=x+\alpha p$；记
$$
s=x_+-x,\qquad y=\nabla f(x_+)-g .
$$
假定曲率条件 $y^Ts>0$（例如严格凸且 Hessian 在该线段正定时成立）。希望新正定矩阵 $B_+$ 满足 $B_+s=y$。BFGS 规则为
$$
\boxed{B_+=B-\frac{Bss^TB}{s^TBs}+\frac{yy^T}{y^Ts}.}
$$
分母严格正；对 $s$ 相乘，前两项恰相消、末项给 $y$，故割线条件精确成立。矩阵显然对称。对任意非零 $v$，
$$
v^TB_+v=v^TBv-\frac{(v^TBs)^2}{s^TBs}+\frac{(v^Ty)^2}{y^Ts}.
$$
前两项之和由 $B$ 内积的 Cauchy–Schwarz 非负，等号仅当 $v$ 与 $s$ 线性相关。若 $v=cs$、$c\ne0$，最后一项等于 $c^2(y^Ts)>0$。其余情况前两项已经严格正，所以 $B_+$ 正定。特别由正定初始矩阵出发，每一步只要保持正曲率就不丢失下一步下降方向。相反，当 $y^Ts\le0$ 时，任何正定 $B_+$ 都不可能满足 $B_+s=y$，因为应有 $s^TB_+s>0$；这不是公式中的一个可任意忽略的小分母。

## 101.2 逆 BFGS 及其代数一致性

令 $H=B^{-1}$、$\rho=1/(y^Ts)$，逆矩阵的更新为
$$
\boxed{H_+=(I-\rho sy^T)H(I-\rho ys^T)+\rho ss^T.}
$$
为直接核对，不预先假设这个式子就是 $B_+^{-1}$。首先 $B_+s=y$，所以 $B_+(I-\rho sy^T)=B_+-\rho yy^T=B-Bss^TB/(s^TBs)$。将此式右乘 $H$ 给
$$
B_+(I-\rho sy^T)H=I-\frac{Bss^T}{s^TBs}.
$$
再右乘 $(I-\rho ys^T)$，交叉项恰因 $\rho s^Ty=1$ 消去，得到
$$
B_+(I-\rho sy^T)H(I-\rho ys^T)=I-\rho ys^T.
$$
加 $B_+\rho ss^T=\rho ys^T$ 即有 $B_+H_+=I$，证毕。对 $y$ 相乘也直接得到 $H_+y=s$。数值实现时可存 $H$ 并用 $p=-Hg$ 避免每步矩阵求逆；也可以采用 $B$ 的因子分解求解方向。两种实现的精确代数等价不代表有限精度误差相同。

## 101.3 行列式与迹的精确变化

记 $D=s^TBs>0,\ c=y^Ts>0$。以 $B^{-1/2}$ 在两侧作合同变换，
$$
B^{-1/2}B_+B^{-1/2}=I-uu^T+vv^T,
\qquad u=B^{1/2}s/\sqrt D,\quad v=B^{-1/2}y/\sqrt c .
$$
此时 $\|u\|=1$，且 $u^Tv=c/\sqrt{Dc}=\sqrt{c/D}>0$。在正交基首向量 $u$ 的坐标中，$u=(1,0,\ldots,0)$，分解 $v=(a,w)$，矩阵写成
$$
\begin{pmatrix}
a^2 & aw^T\\
aw & I+ww^T
\end{pmatrix}.
$$
因为 $a\ne0$，消去第一列下部，得到下块 Schur 补 $(I+ww^T)-ww^T=I$，行列式为 $a^2$（$d=1$ 时直接成立）。由合同变换的行列式关系，
$$
\boxed{\frac{\det B_+}{\det B}=\frac{y^Ts}{s^TBs}.}
$$
另外利用秩一矩阵的迹 $\operatorname{tr}(aa^T)=\|a\|^2$，直接读取
$$
\boxed{\operatorname{tr}B_+-\operatorname{tr}B
=-\frac{\|Bs\|^2}{s^TBs}+\frac{\|y\|^2}{y^Ts}.}
$$
两条公式将整个矩阵谱的趋势压缩为本步向量比值，下一章将借此构造全程势函数；目前没有由单步正定性推出整个谱一致有界的断言。

## 101.4 正定二次型的精确线搜索

设 $f(x)=\tfrac12x^TAx-b^Tx+c_0$，其中 $A$ 固定对称正定，唯一解 $x_*=A^{-1}b$，$g_k=Ax_k-b$。从任意正定 $B_0$ 开始迭代，只要 $g_k\ne0$，令 $p_k=-B_k^{-1}g_k$，精确线搜索给
$$
\alpha_k=-\frac{g_k^Tp_k}{p_k^TAp_k}>0,\qquad
g_{k+1}=g_k+As_k,\quad s_k=\alpha_kp_k.
$$
因此 $g_{k+1}^Ts_k=0$；曲率 $y_k=As_k$ 总满足 $s_k^Ty_k>0$，可进行 BFGS 更新。本节证明以下归纳不变量：在第 $k$ 步开始，对所有早于它的非零步 $s_i$，
$$
B_k s_i=A s_i,\qquad g_k^Ts_i=0,
$$
且这些过去的步两两 $A$ 共轭，即 $s_i^TAs_j=0$ 当 $i\ne j$。当 $k=0$ 无过去步，条件空成立。若下一步非零，由对称性及方向方程
$$
s_i^TAp_k=s_i^TB_kp_k=-s_i^Tg_k=0 .
$$
所以 $s_k$ 与过去步全部 $A$ 共轭。梯度更新给 $g_{k+1}^Ts_i=g_k^Ts_i+s_k^TAs_i=0$，新步也由精确线搜索保持正交。新 BFGS 更新的割线条件给 $B_{k+1}s_k=As_k$。对过去步，两个秩一校正都为零，因为 $s_k^TB_ks_i=s_k^TAs_i=0$ 及 $y_k^Ts_i=s_k^TAs_i=0$。于是 $B_{k+1}s_i=B_ks_i=As_i$，整个不变量得到延续。

所有非零 $A$ 共轭步线性无关：若 $\sum c_i s_i=0$，用 $s_j^TA$ 左乘得 $c_j s_j^TAs_j=0$，故 $c_j=0$。在 $d$ 维空间至多有 $d$ 个这类步。如果经历 $d$ 个非零步，则 $g_d$ 与整个基正交，即 $g_d=0$，$x_d=x_*$。因此在精确算术、精确线搜索下，BFGS 对任意严格正定二次型至多 $d$ 步终止。此证明并未将 $B_0$ 限定为单位矩阵，也未推导一般非二次函数的有限终止，更不能据此保证浮点运算中的精确终止。

## 习题

<div data-mb-exercise="ch101-ex01">

证明 BFGS 公式满足割线条件与严格正定性，并指出负曲率与正定割线的矛盾。

</div>
<div data-mb-exercise="ch101-ex02">

通过直接矩阵乘法验证逆 BFGS 公式，而非引用求逆公式。

</div>
<div data-mb-exercise="ch101-ex03">

证明行列式比与迹的变化式，给出 $d=1$ 时的更新。

</div>
<div data-mb-exercise="ch101-ex04">

证明正定二次函数精确线搜索下的共轭不变量，并由此给出至多 $d$ 步终止。

</div>
<div data-mb-exercise="ch101-ex05">

设 $A=\operatorname{diag}(2,4)$、$f(x)=x^TAx/2$、$x_0=(1,1)^T$，$B_0=I$，用有理算术计算第一步和更新矩阵 $B_1$，再验证第二步到达零点。

</div>

[本章习题解答](SOLUTIONS.md#第一百零一章)
