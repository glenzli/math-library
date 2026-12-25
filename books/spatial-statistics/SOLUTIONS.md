# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 预测误差的均值为 $a+m(w_1+w_2-1)$。它对所有 $m$ 都为零，特别要在 $m=0$ 和 $m=1$ 时为零，所以必须有 $a=0$、$w_1+w_2=1$；这两个条件也足以使误差均值恒为零。

写 $w_2=t$、$w_1=1-t$。独立性使三个中心化变量的交叉协方差都为零，因此式 (1.1) 给出
$$
V(w)=2+(1-t)^2+4t^2
=\frac{14}{5}+5\left(t-\frac15\right)^2.
$$
唯一最优权重为 $(4/5,1/5)^{\mathsf T}$，最小误差方差为 $14/5$。等权平均的误差方差是 $2+1/4+4/4=13/4$，比最优规则大 $9/20$。方差较小的第一处观测在最优规则中占有更大的权重。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 按位置 $s_1,s_3$ 的顺序排列观测。由例 1.4，
$$
C=\begin{pmatrix}1&r^2\\r^2&1\end{pmatrix},\qquad
c=\begin{pmatrix}r\\r\end{pmatrix},\qquad v_*=1.
$$
观测矩阵的二次型是 $(x+r^2y)^2+(1-r^4)y^2$，对非零的 $(x,y)$ 为正。设两个权重为 $a,b$。式 (1.2) 的前两行相减，得到 $(1-r^2)(a-b)=0$。由 $|r|<1$ 及 $a+b=1$，得 $a=b=1/2$。代回第一行，得到 $\lambda=r-(1+r^2)/2$。由式 (1.3)，预测中间点的最小误差方差为
$$
V_{\mathrm{mid}}=1-r-\lambda=\frac{(1-r)(3-r)}2.
$$
例 1.4 的端点误差方差为 $V_{\mathrm{end}}=(1+r)V_{\mathrm{mid}}$。因为 $V_{\mathrm{mid}}>0$，所以 $r>0$ 时预测中间点的误差方差较小，$r=0$ 时两者相等，$r<0$ 时预测中间点的误差方差反而较大。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 已知 $m$ 时，给出的规则对任意 $b$ 都无偏：$Y-m\mathbf 1$ 的均值向量为零，而目标均值为 $m$。误差是 $b^{\mathsf T}(Y-m\mathbf 1)-(Z_*-m)$，其方差仍由式 (1.1) 的二次式给出，把 $w$ 换成 $b$ 即可。

取 $u=C^{-1}c$。利用 $Cu=c$ 和 $C$ 的对称性展开，得
$$
V(b)=v_*-c^{\mathsf T}C^{-1}c+(b-u)^{\mathsf T}C(b-u).
$$
由 $C$ 正定，右边最后一项只在 $b=u$ 时为零。因此，已知均值时的最小误差方差为 $v_*-c^{\mathsf T}C^{-1}c$。

未知均值时，由命题 1.3，最优权重 $w$ 满足
$$
w-u=\frac{1-\mathbf 1^{\mathsf T}u}{D}\,q,\qquad
q=C^{-1}\mathbf 1,\qquad D=q^{\mathsf T}Cq>0.
$$
把它代入刚才的二次式，得到未知均值所增加的误差方差为
$$
(w-u)^{\mathsf T}C(w-u)
=\frac{(1-\mathbf 1^{\mathsf T}u)^2}{D}.
$$
两种最小误差方差相等，当且仅当 $\mathbf 1^{\mathsf T}u=1$。这正是已知均值时的最优规则可以写成 $u^{\mathsf T}Y$、不再需要代入 $m$ 的情形。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 观测的中心化变量是 $U$ 和 $U+T$，所以
$$
C=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$
它的二次型是 $(h_1+h_2)^2+h_2^2$。若这个量为零，则 $h_2=0$ 且 $h_1+h_2=0$，从而 $h_1=h_2=0$。因此 $C$ 正定。

由命题 1.2，所有无偏权重都可写成 $w=(1-t,t)^{\mathsf T}$。对应的误差与误差方差分别是
$$
\widehat Z_*-Z_*=(t-2)T-\tau W,\qquad
V(w)=(t-2)^2+\tau^2,
$$
其中用到了 $T,W$ 的独立性。允许 $t$ 取任意实数时，唯一最优点是 $t=2$，即 $w=(-1,2)^{\mathsf T}$，最小误差方差为 $\tau^2$。若要求权重非负，就有 $0\le t\le1$。此时 $2-t\ge1$，且只在 $t=1$ 时取等号，所以最优规则改用 $Z_2$，最小误差方差增至 $1+\tau^2$。

当 $\tau=0$ 时，不受非负约束的最优规则能精确预测：$-Z_1+2Z_2=m+U+2T=Z_*$。这里观测协方差虽然正定，目标却恰好是两处观测的线性组合。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 两种模型中的 $D$ 都关于零对称，均值为零。模型甲中 $\mathbb E[D^2]=1$；模型乙中 $\mathbb E[D^2]=4(1/8+1/8)=1$。由 $U,D$ 独立，$\operatorname{Cov}(U,D)=0$。因此两个模型的均值都为 $(m,m)^{\mathsf T}$，按 $Z_1,Z_*$ 排列的协方差矩阵都为
$$
\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$

只有一个观测时，命题 1.2 要求唯一的无偏权重是 $1$，所以最优预测为 $\widehat Z_*=Z_1$。两种模型的预测误差都为 $-D$，误差方差都为 $1$。模型甲的误差绝对值恒为 $1$，所以超过 $3/2$ 的概率是 $0$；模型乙的误差绝对值在 $D=2$ 或 $D=-2$ 时超过 $3/2$，概率为 $1/4$。因此，同样的误差方差不能确定误差超过某个阈值的概率。

</div>

<div data-mb-solution="ch01-ex06-answer" data-mb-for="ch01-ex06">

**练习 1.6 解答。** 观测协方差为

$$
C=\begin{pmatrix}
1&1&0\\
1&1&0\\
0&0&1
\end{pmatrix},\qquad c=0,\quad v_*=1 .
$$

核空间由 $(1,-1,0)^{\mathsf T}$ 张成，与 $\mathbf1$ 正交。取 $q=(1/2,1/2,1)^{\mathsf T}$，则 $Cq=\mathbf1$、$\mathbf1^{\mathsf T}q=2$。式 (1.5) 给一个最优权重 $(1/4,1/4,1/2)^{\mathsf T}$。所有最优权重满足 $w_1+w_2=1/2$、$w_3=1/2$，它们给同一个预测 $(Z_1+Z_3)/2$。预测误差是 $(U+V)/2-W$，由独立性，其方差为 $1/4+1/4+1=3/2$。

</div>

<div data-mb-solution="ch01-ex07-answer" data-mb-for="ch01-ex07">

**练习 1.7 解答。** $(Z_1+Z_2)/2=m$。此时观测协方差的核空间由 $(1,1,0)^{\mathsf T}$ 张成，$\mathbf1$ 在该空间的投影为 $k=(1,1,0)^{\mathsf T}$。有 $c=(1,-1,0)^{\mathsf T}$、$v_*=2$，取 $u=(1/2,-1/2,0)^{\mathsf T}$ 满足 $Cu=c$ 且垂直于核。由式 (1.4)，$w_0=(1,0,0)^{\mathsf T}$，最小误差方差是 $2-u^{\mathsf T}c=1$，直接预测 $Z_1$ 所余的误差为 $-W$。核空间中任何非零向量的权重和均非零，因此该最优权重唯一。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由命题 2.3，$C(h)=8-\gamma(h)$。各站的方差都是 $8$，所以相关系数为 $C(h)/8$。由定义 2.2，平方差的期望为 $2\gamma(h)$。结果如下：

| 位移 | 协方差 | 相关系数 | 平方差的期望 |
|---|---:|---:|---:|
| $(1,0)$ | $6$ | $3/4$ | $4$ |
| $(0,1)$ | $-2$ | $-1/4$ | $20$ |

颠倒次序不改变结果：协方差是对称的，差值虽变号，平方却不变。这两个位移的长度都是 $1$，半变异值却不同，因而本题中的半变异不能写成只依赖站距的函数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 按题中的站位顺序编号。位移 $(1,0)$ 有配对 $(1,2)$ 和 $(2,3)$，位移 $(0,1)$ 只有配对 $(3,4)$。用定义 2.5 计算，
$$
\widehat\gamma_z((1,0))=\frac{(7-4)^2+(8-7)^2}{4}=\frac52,
\qquad
\widehat\gamma_z((0,1))=\frac{(12-8)^2}{2}=8.
$$
距离为 $1$ 的站对恰好是这三对，所以合并结果为 $(9+1+16)/6=13/3$。

合并估计是水平方向估计的 $\frac23$ 加上竖直方向估计的 $\frac13$。因为站位固定，且场是二阶平稳的，由命题 2.6 和期望的线性性，合并估计的期望是
$$
\frac23\gamma((1,0))+\frac13\gamma((0,1)).
$$
两个权重都为正。因此，期望同时等于两方向各自的理论值，当且仅当两个方向的理论值相同。二阶平稳并不保证这一点。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 两个预测式的权重和都是 $1$，而各站与目标有共同的常数均值，故两者均无偏。对任意一式，记所用的两站为 $P,Q$。预测误差在 $P,Q,O$ 三处的系数是 $(\frac12,\frac12,-1)$。它的均方误差等于方差，可用命题 2.7 的零和公式。对角项因 $\gamma(0)=0$ 而消失，其余各对出现两次，故
$$
\operatorname{Var}\!\left(\tfrac12 Z(P)+\tfrac12 Z(Q)-Z(O)\right)
=-2\left[\tfrac14\gamma(Q-P)-\tfrac12p-\tfrac12p\right]
=2p-\tfrac12\gamma(Q-P).
$$
$E,W$ 相距 $2$，所以第一个均方误差为 $2p-r/2$；$E,N$ 相距 $\sqrt{2}$，所以第二个为 $2p-q/2$。若 $r>q$，第一个更小；若 $r<q$，第二个更小；若 $r=q$，两者相等。虽然所有测站到目标一样远，参与平均的两站彼此怎样相关，仍会影响误差。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由二阶平稳性和命题 2.3，$C(h)=v-\gamma(h)=-v$。对每个固定的 $s$，
$$
\operatorname{Var}(Z(s+h)+Z(s))=2v+2C(h)=0.
$$
这个和的均值为 $2m$，所以它以概率 $1$ 等于 $2m$，移项即得所求的关系。

给定任意 $g$，在固定位置 $s+g$ 应用刚得到的关系，有 $Z(s+g+h)-m=-(Z(s+g)-m)$，以概率 $1$ 成立。两边乘以 $Z(s)-m$ 再取期望；各乘积可积，因为各站变量有有限二阶矩。由定义 2.1，
$$
C(g+h)=-C(g).
$$
再次使用命题 2.3，得 $\gamma(g+h)=v+C(g)=2v-\gamma(g)$。取 $g=h$，便有 $\gamma(2h)=2v-\gamma(h)=0$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。**

1. 取 $v=3$ 时，每站自身的候选方差为 $3$，边两端的候选协方差为 $2$，对角线两端的候选协方差为 $0$。任取三个顶点，其中恰有一个顶点与另外两点都通过边相连，另外两点互为对角。把这个顶点的系数记为 $x$，其余系数记为 $y,z$，则按命题 2.7 第一式的二次型算出的方差为
   $$
   3x^2+4xy+4xz+3y^2+3z^2
   =\frac{x^2}{3}
   +3\left(y+\frac{2x}{3}\right)^2
   +3\left(z+\frac{2x}{3}\right)^2\ge 0.
   $$
   所以每组三站都通过了非负方差检验。

2. 按题设顺序取 $a=(1,-1,-1,1)$，其系数和为零。四条边对应的系数乘积都是 $-1$，两条对角线对应的乘积都是 $1$。由于双重求和把每条边和对角线各计两次，且零位移处的半变异为零，
   $$
   \sum_{i,j=1}^4 a_i a_j\gamma(s_j-s_i)
   =2(-4\cdot 1+2\cdot 3)=4.
   $$
   如果这些值来自同一个二阶平稳场，命题 2.7 的第二式将给出方差 $-4$，矛盾。系数和为零已经消去了 $v$，因此改选 $v$ 不能使这组半变异值合法。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 面积权重为 $a=(1/2,1/4,1/4)^\mathsf{T}$，等权权重为 $b=(1/3,1/3,1/3)^\mathsf{T}$。两组权重都和为一，由命题 3.2，两种平均的期望均为 $m$。方差分别为
$$
\begin{aligned}
a^\mathsf{T}\Sigma a
&=9\left(\frac14+\frac1{16}+\frac1{16}\right)
  +2\left(\frac68+\frac3{16}\right)=\frac{21}{4},\\
b^\mathsf{T}\Sigma b
&=\frac{27+2(6+0+3)}9=5.
\end{aligned}
$$
差的权重向量为 $a-b=(2,-1,-1)^\mathsf{T}/12$，所以
$$
\operatorname{Var}(A_a-A_b)
=\frac{9(4+1+1)+2(-12+0+3)}{144}
=\frac14.
$$
差的方差为正，说明两个平均并不几乎必然相等。等权平均虽然方差更小，却把第一块地的份额从 $1/2$ 改成了 $1/3$，不能作为题定面积平均的同一个量。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 将 $[0,1]$ 等分成 $n$ 个正长度小区间。第一列网格在每格内部选有理点，第二列在每格内部选无理点；每个小区间都容许这两种选择。尺度均为 $1/n$。第一列的每个网格和都是 $m+U$，第二列的每个网格和都是 $m$，所以这两列各自均方收敛，却没有共同的极限：两个极限的均方距离的平方为 $\mathbb E U^2=1$。

这里的协方差是 $C(s,t)=\mathbf{1}_{\mathbb Q}(s)\mathbf{1}_{\mathbb Q}(t)$。例如 $C(0,0)=1$，但固定 $t=0$、让无理数 $s$ 趋于零，所得协方差始终为零。因而命题 3.6 所要求的协方差连续性不成立。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 固定 $L>0$。在 $[0,L]$ 上取小区间 $B_i$ 和选点 $s_i$，依命题 3.2，
$$
\operatorname{Cov}(S_P(1/L),Z(0))=\frac1L\sum_i |B_i|C(s_i,0).
$$
右边是连续函数 $s\mapsto C(s,0)$ 的归一化黎曼和。左边由命题 3.6 的均方收敛和柯西–施瓦茨不等式趋于 $\operatorname{Cov}(A_L,Z(0))$。两边取极限即得第一式。

现在令 $L\downarrow0$。由 $C$ 在 $(0,0)$ 连续，$C(s,0)$ 在 $[0,L]$ 上以及 $C(s,t)$ 在 $[0,L]^2$ 上都一致接近 $C(0,0)$。因此第一式给出的协方差趋于 $C(0,0)$，命题 3.6 给出的 $\operatorname{Var}(A_L)$ 也趋于 $C(0,0)$。又因 $A_L$ 和 $Z(0)$ 的期望同为 $m$，
$$
\mathbb E|A_L-Z(0)|^2
=\operatorname{Var}(A_L)+C(0,0)-2\operatorname{Cov}(A_L,Z(0))
\longrightarrow 0.
$$
这里最后一项不可省略：两个随机变量即便有相同方差，也不一定在均方距离上接近。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 用 $U,V$ 不相关且各自方差为一，可得
$$
C(s,t)=\cos s\cos t+\sin s\sin t=\cos(s-t).
$$
余弦是偶函数，所以这确实是仅依赖距离的连续协方差，各点方差为一。在命题 3.6 的双重积分中，分别对两项的分离因子积分，得到
$$
\begin{aligned}
\operatorname{Var}(\bar Z_{[0,L]})
&=\frac1{L^2}\left[
\left(\int_0^L\cos s\,ds\right)^2+
\left(\int_0^L\sin s\,ds\right)^2\right]\\
&=\frac{\sin^2 L+(1-\cos L)^2}{L^2}
=\frac{2(1-\cos L)}{L^2}.
\end{aligned}
$$
$L=2\pi$ 时，正弦和余弦在整个周期上都平均为零，方差为零；$L=3\pi$ 时，方差反而升到 $4/(9\pi^2)$。因此即使两个区间有同一个左端点，且协方差连续并只依赖距离，扩大区间也不保证方差单调下降。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 题给协方差在 $D\times D$ 上连续，命题 3.6 适用。由于协方差的两个指数因子分别只含一组坐标，而 $|D|=L_1L_2$，积分可以分开：
$$
\operatorname{Var}(\bar Z_D)
=\sigma^2\prod_{i=1}^2
\left(\frac1{L_i^2}\int_0^{L_i}\int_0^{L_i}
 e^{-|u-v|/\ell_i}\,dv\,du\right)
=\sigma^2 F(L_1/\ell_1)F(L_2/\ell_2).
$$
最后一步是命题 3.8 中的一维积分计算。这里分开的是协方差的积分，不需要假设两个方向的随机变化独立。

由 $xF(x)\to 2$，当两条边都趋于无穷时，两个 $L_iF(L_i/\ell_i)$ 分别趋于 $2\ell_i$，所以
$$
L_1L_2\operatorname{Var}(\bar Z_D)\longrightarrow 4\sigma^2\ell_1\ell_2.
$$
若只让 $L_1$ 增长，第二个因子固定，因而
$$
L_1\operatorname{Var}(\bar Z_D)
\longrightarrow 2\sigma^2\ell_1 F(L_2/\ell_2).
$$
仅凭总面积很大，不能在两个方向上都使用长区间近似。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 均值已知时，按命题 4.2 解 $Kw=k$，即 $2w_1+w_2=1$、$w_1+3w_2=1$，得到 $w=(2/5,1/5)^\top$。预测为
$$
\mu+\frac25(X_1-\mu)+\frac15(X_2-\mu),
$$
最小误差为 $2-(2/5+1/5)=7/5$。

均值未知时，式 (4.3) 的第一行减第二行给出 $w_1-2w_2=0$。结合 $w_1+w_2=1$，得 $w=(2/3,1/3)^\top$，预测为 $(2X_1+X_2)/3$。代回第一行得 $\lambda=1-5/3=-2/3$，最小误差为
$$
2-w^\top k-\lambda=2-1+\frac23=\frac53.
$$
此时 $\operatorname{Cov}(X,T-\widehat T)=\lambda\mathbf1$，所以所问的协方差为 $-2/3$。误差与 $X_1-X_2$ 正交，但与 $X_1$ 并不正交。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 设两个区间的共同长度为 $L=1/2$，两个观测依次为 $X_1,X_2$。协方差仍连续，故可用式 (4.4)。每块的方差为
$$
\frac{2}{L^2}\int_0^L(L-h)(1-h)\,dh
=1-\frac L3=\frac56.
$$
在第一个区间取 $s$，第二个取 $t$，有 $C(s,t)=1-t+s$。将它在两个区间上平均，得 $1-3/4+1/4=1/2$。目标为 $Z(0)$，在两块上分别平均 $C(0,t)=1-t$，得到 $k=(3/4,1/4)^\top$，而 $v=1$。

式 (4.3) 的两行相减得到
$$
\left(\frac56-\frac12\right)(w_1-w_2)=\frac34-\frac14.
$$
结合权重和为一，得 $w=(5/4,-1/4)^\top$，代回得 $\lambda=-1/6$。预测为 $(5X_1-X_2)/4$，最小误差为 $1-7/8+1/6=7/24$。

加上非负限制后，将权重写成 $(a,1-a)^\top$，其中 $0\le a\le1$。相对无非负限制的最优解，权重差为 $(a-5/4,-(a-5/4))^\top$。由命题 4.3 的误差分解，多出的误差是 $\frac23(a-5/4)^2$。在 $[0,1]$ 上它在 $a=1$ 处最小。因此受限预测是 $X_1$，误差为 $7/24+\frac23(1/4)^2=1/3$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 必要且充分的条件是 $q=p$ 且 $v\ge p^2$。因为 $\operatorname{Var}(X_1-X_2)=0$，而两者的均值相同，所以 $X_1=X_2$ 几乎处处，必有 $q=p$。再由
$$
0\le\operatorname{Var}(T-pX_1)=v-p^2
$$
得到第二个条件。反过来，在这两个条件下，取独立的均值为零、方差为一的 $U,V$，令
$$
X_1=X_2=\mu+U,\qquad T=\mu+pU+\sqrt{v-p^2}\,V.
$$
直接取方差和协方差即可核对全部给定数值；等号 $v=p^2$ 时也成立。

已知均值时，方程 $Kw=k$ 只要求 $w_1+w_2=p$。由命题 4.2，预测是 $\mu+p(X_1-\mu)$，最小误差是 $v-p^2$。未知均值时，权重和必须为一，所以每组可行权重都预测 $X_1$，误差为
$$
v-2p+1=(v-p^2)+(p-1)^2.
$$
前一种误差恰在 $v=p^2$ 时为零；后一种还要求 $p=1$，即 $p=q=1$ 且 $v=1$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 给新观测取零权重就能保留旧预测，所以最小误差不会增大。原误差 $e$ 由命题 4.3 与所有旧观测差 $X_j-X_1$ 正交。若 $\operatorname{Cov}(e,Y-X_1)=0$，它也与新增的差正交。按同一命题的最优性条件，旧预测在扩充后的模型中仍然最优。

反之，令 $\gamma=\operatorname{Cov}(e,Y-X_1)\ne0$，$\sigma^2=\operatorname{Var}(Y-X_1)$。若 $\sigma^2=0$，则 $Y-X_1$ 几乎处处为零，与 $\gamma\ne0$ 矛盾。故 $\sigma^2>0$。预测 $\widehat T+t(Y-X_1)$ 仍然无偏，其误差为
$$
\mathbb E[e^2]-2t\gamma+t^2\sigma^2.
$$
取 $t=\gamma/\sigma^2$，误差就比原来减少 $\gamma^2/\sigma^2>0$。

例如，取相互独立的均值为零、方差为一的 $U,V,W$。原来只观测 $X_1=\mu+U$，目标为 $T=\mu+U+W$，新增 $Y=\mu+V$。原预测只能是 $X_1$，故 $e=W$。差 $Y-X_1=V-U$ 的方差为 $2$，但它与 $W$ 的协方差为零，加入 $Y$ 不改变最小误差。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由命题 4.2，已知均值时的最小误差是 $R(w_0)$。对于任意权重和为一的 $w$，已知均值时的中心化预测恰等于 $w^\top X$。所以由式 (4.2)，未知均值所多出的最小误差，就是在 $\mathbf1^\top d=r$ 下最小化 $d^\top Kd$，其中 $d=w-w_0$、$r=1-\mathbf1^\top w_0$。

（1）取 $d=rz/(\mathbf1^\top z)$。这个改动满足约束，且 $Kd=0$，故多出的最小误差为零。又因为 $z^\top X$ 的方差为零、均值为 $\mu\mathbf1^\top z$，所以 $z^\top X/(\mathbf1^\top z)=\mu$ 几乎处处。

（2）此时 $\mathbf1$ 与 $\ker K$ 正交。由命题 4.2 证明中使用的实对称矩阵列空间性质，$Kh=\mathbf1$ 有解。并且 $\mathbf1^\top h=h^\top Kh>0$：若为零，按同一证明中的方差论证便有 $Kh=0$，与 $Kh=\mathbf1$ 矛盾。

取 $d_*=\dfrac{r}{\mathbf1^\top h}h$。任意其他满足约束的 $d$ 可写成 $d_*+b$，其中 $\mathbf1^\top b=0$。由于 $Kd_*=\dfrac{r}{\mathbf1^\top h}\mathbf1$，有 $b^\top Kd_*=0$，所以
$$
d^\top Kd=d_*^\top Kd_*+b^\top Kb
\ \ge\ d_*^\top Kd_*=\frac{(1-\mathbf1^\top w_0)^2}{\mathbf1^\top h}.
$$
右端就是所求误差差值。两种误差相等当且仅当 $\mathbf1^\top w_0=1$。在这一情形的假设下，给 $w_0$ 或 $h$ 换一组方程解只会加上权重和为零的核向量，因此差值不依赖解的选择。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 旧方向空间由 $X$ 张成。由命题 5.1，从 $A$ 和 $B$ 中分别扣去在 $X$ 方向上的投影，得到
$$
\widehat T_0=Y_1+\tfrac{2}{4}X=\tfrac12(Y_1+Y_2),\qquad
\widehat Z_0=Y_1+\tfrac{4}{4}X=Y_2.
$$
故 $e_0=A-\tfrac12X$，$R=B-X$。旧误差方差为 $5-2^2/4=4$，创新方差为 $d=6-4^2/4=2$。两个残差的协方差为
$$
c=\operatorname{Cov}(A,B)
-\frac{\operatorname{Cov}(A,X)\operatorname{Cov}(B,X)}{\operatorname{Var}(X)}
=1-\frac{2\cdot4}{4}=-1.
$$
由命题 5.2，新观测的权重是 $c/d=-1/2$，因而
$$
\widehat T_+=\tfrac12Y_1+Y_2-\tfrac12 Z,\qquad
\operatorname{Var}(T-\widehat T_+)=4-\tfrac12=\tfrac72.
$$
三个权重的和仍为 $1$。新观测的权重不必为正；这里创新与旧误差负相关，应从旧预测中减去半个创新。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 并集上的积分是两块积分之和。用总面积 $5$ 归一化，有
$$
Z=\tfrac25Y_1+\tfrac35Y_2.
$$
这是权重和为 $1$ 的恒等式，故由命题 5.3，创新方差为零，$Z$ 完全冗余。将旧权重改为 $w-\tfrac25b$ 和 $1-w-\tfrac35b$，新预测便为
$$
\left(w-\tfrac25b\right)Y_1+\left(1-w-\tfrac35b\right)Y_2+bZ
=wY_1+(1-w)Y_2.
$$
权重和为 $1$，预测量没有改变，因此仍然最优。这里用的是各次观测都成立的面积加权关系，而不是某一次三条读数恰好满足等式。

若 $\operatorname{Var}(Y_1-Y_2)>0$，任何两个等价的两项权重和为 $1$ 的表示，其首项系数之差乘 $Y_1-Y_2$ 几乎处处为零，所以该系数之差只能为零。代入 $Z$ 的恒等式后，对给定的 $b$，上面两项旧权重因而是唯一的可能。题设非负性恰好要求 $b\ge0$、$w-\tfrac25b\ge0$、$1-w-\tfrac35b\ge0$，即
$$
0\le b\le\min\left\{\tfrac52w,\ \tfrac53(1-w)\right\}.
$$

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 记 $e_0=T-\widehat T_0$、$d_Q=\operatorname{Var}(R_Q)$、$c_Q=\operatorname{Cov}(e_0,R_Q)$。由于 $\varepsilon$ 与每条旧观测不相关，它也与每个旧零和方向不相关。于是
$$
Z-\widehat Q_0=R_Q+\varepsilon
$$
是零均值的，且与旧方向正交。由命题 5.1，$\widehat Z_0=\widehat Q_0$，上式就是 $Z$ 的创新。又因 $\varepsilon$ 与 $Q$、$T$ 和旧观测均不相关，它与 $R_Q$ 和 $e_0$ 也不相关。因此
$$
d_Z=d_Q+\tau^2,\qquad c_Z=c_Q.
$$
命题 5.2 给出添入 $Z$ 的减少量 $c_Q^2/(d_Q+\tau^2)$。若 $d_Q>0$，直接添入 $Q$ 的减少量为 $c_Q^2/d_Q$；因为 $\tau^2>0$，前者严格小于后者当且仅当 $c_Q\ne 0$。若 $d_Q=0$，则零均值的 $R_Q$ 几乎处处为零，$c_Q=0$。这时两种减少量都为零：实际收到的读数虽然有正方差的创新 $\varepsilon$，却不能改进对这个目标的预测。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 当 $m$ 未知时，唯一的旧无偏预测形式是 $Y_1$。对 $T$ 的旧误差为 $2U$，方差为 $4$；$Z$ 的创新为 $U$，所以 $d=1$，$c=2$。由命题 5.2，
$$
\widehat T_+=Y_1+2(Z-Y_1)=2Z-Y_1=T.
$$
新误差方差为零。由 $d>0$ 及命题 5.3，可用预测量集合确实扩大了。

当 $m$ 已知时，旧观测已能给出 $m+3(Y_1-m)=T$，旧误差方差就是零。由于 $Z-m=2(Y_1-m)$，添入 $Z-m$ 并没有扩大中心化观测的张成空间；简单 Kriging 的创新为零。由命题 5.4，新预测仍是 $m+3(Y_1-m)$，误差方差仍为零。中心化后的线性相关，在均值未知时并不能代替权重和为 $1$ 的表示。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 最初的预测是 $Y_1$，误差为 $A+2B$，方差为 $5$。先添 $Z_1$ 时，创新是 $A$，与目标旧误差的协方差为 $1$。由命题 5.2，方差减少 $1$，预测更新为 $Z_1$，剩余误差是 $2B$。

此时，用 $Y_1,Z_1$ 预测 $Z_2$ 的最优预测是 $Z_1$：这个预测无偏，误差 $B$ 与唯一的旧差值方向 $Z_1-Y_1=A$ 正交，满足命题 5.1 的条件。因此第二步的创新是 $B$，其方差为 $1$，与当前目标误差 $2B$ 的协方差为 $2$。第二步减少 $4$，最终预测为
$$
Z_1+2(Z_2-Z_1)=2Z_2-Z_1=T.
$$

若先添 $Z_2$，第一步的创新是 $A+B$，方差为 $2$，与旧目标误差的协方差为 $3$。这一步减少 $9/2$，更新后的目标误差为
$$
A+2B-\tfrac32(A+B)=\tfrac12(B-A).
$$
现在再添 $Z_1$。以 $Z_1$ 为目标应用命题 5.2，它原来相对于 $Y_1$ 的误差是 $A$，在 $A+B$ 方向上的更新系数是 $1/2$。所以第二步的创新为 $A-\tfrac12(A+B)=\tfrac12(A-B)$，方差为 $1/2$。当前目标误差恰是该创新的相反数，第二步再减少 $1/2$，误差方差也降到零。

两种次序的总减少量都是 $5$，但每一步分到的减少量不同。若分别与最初的旧表比较，两条读数的减少量是 $1$ 和 $9/2$，相加得到 $11/2$，甚至超过原误差方差。两条读数都包含方向 $A$；第二次更新必须针对已经扩充过的观测表重新形成创新。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 由于 $u_1,u_2$ 是正交单位轴，$2u_1$ 在两轴上的投影分别为 $2,0$，$2u_2$ 的投影分别为 $0,2$。由式 (6.3)，
$$
C_A(2u_1)=4\cdot 2^{-(2/2)^2}=2,\qquad
C_A(2u_2)=4\cdot 2^{-(2/1)^2}=\frac14.
$$
两点方差同为 $4$。由式 (6.1)，两组点值差的方差分别为 $2(4-2)=4$ 和 $2(4-1/4)=15/2$。所以在相同距离下，沿 $u_2$ 方向的差值波动更大。

对 $(1,0)$ 和 $(0,1)$，在两条轴上的投影平方都分别为 $1/2$ 和 $1/2$，因此两者的协方差均为
$$
4\cdot 2^{-\left((1/2)/4+(1/2)/1\right)}=4\cdot 2^{-5/8}.
$$
这两个滞后测不出差别，但 $2u_1$ 和 $2u_2$ 等长而有不同协方差，模型并非各向同性。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 若 $C_0(Ah)$ 各向同性，则 $\varphi(\|Ah\|)$ 在所有单位向量 $h$ 上取同一值。由于 $\varphi$ 严格递减，$\|Ah\|^2$ 在所有单位向量上也取同一值，记为 $c\ge 0$。

设 $p,q$ 是 $A$ 的两列。分别取 $h=(1,0)$ 和 $h=(0,1)$，得到 $\|p\|^2=\|q\|^2=c$。再取 $h=(1,1)/\sqrt2$，得到
$$
c=\frac{\|p+q\|^2}{2}=c+p\cdot q.
$$
因此 $p\cdot q=0$，即 $A^{\mathsf T}A=cI_2$。

反之，若 $A^{\mathsf T}A=cI_2$，则 $\|Ah\|^2=h^{\mathsf T}A^{\mathsf T}Ah=c\|h\|^2$，从而 $C_0(Ah)=\varphi(\sqrt c\,\|h\|)$ 只依赖于长度。若 $A$ 奇异，存在非零 $h$ 满足 $Ah=0$。假如变换后仍各向同性，上式推出 $c=0$，从而 $Ah=0$ 对所有 $h$ 成立，即 $A=0$。因此奇异但非零的变换必引入各向异性。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 任取实系数向量 $a=(a_0,a_1,a_2)^{\mathsf T}$，将二次型配方：
$$
a^{\mathsf T}Ma
=\bigl(a_0+r(a_1+a_2)\bigr)^2
+\frac{1+t-2r^2}{2}(a_1+a_2)^2
+\frac{1-t}{2}(a_1-a_2)^2.
$$
若 $t\ge 2r^2-1$，再用题设 $t\le 1$，三项均非负。若 $t<2r^2-1$，取 $a=(-2r,1,1)^{\mathsf T}$，第一、三项为零，第二项严格为负。因此这个界是充要条件。

反例 6.3 中 $r=7/8$，故下界为 $2(7/8)^2-1=17/32$。候选值 $t=49/128$ 小于这个下界，三个配对数不能同时成立。

当 $t=2r^2-1$ 时，仍取 $a=(-2r,1,1)^{\mathsf T}$，二次型为零。因为 $M$ 是点值的协方差矩阵，这意味着 $Y_1+Y_2-2rY_0$ 的方差为零。三个点值已中心化，所以
$$
Y_1+Y_2=2rY_0
$$
以概率一成立。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 给定 $s_1,\ldots,s_n$，其协方差矩阵的第 $i,j$ 项是 $C_0(As_i-As_j)$。若 $As_1,\ldots,As_n$ 两两不同，定义 6.2 中 $C_0$ 的严格正定性说明，这个矩阵的二次型对非零系数向量严格为正。因此它的零空间只有零向量，矩阵可逆。若有 $As_i=As_j$ 且 $i\ne j$，第 $i$ 行和第 $j$ 行完全相同，矩阵不可逆。

在给定例子中，$C_A$ 来自命题 6.6 中 $V=1$ 的基准函数和变换 $A(h_1,h_2)=(h_1,0)$。两站的像重合，所以站间相关 $\rho=1$。目标与两站的横坐标相差一，故 $r_1=r_2=1/2$。由命题 6.8，最优权重恰好是所有满足 $w_1+w_2=1/2$ 的实数对。两站中心化点值以概率一相等，因此这些权重给出的预测都等于
$$
m+\frac12\bigl(Z((0,0))-m\bigr)
$$
（以概率一计），最小误差方差是 $1-(1/2)^2=3/4$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 这是式 (6.3) 取 $V=1$、沿坐标轴的半轴长为 $1,1/2$ 的模型。由三个滞后 $(1,0),(2,0),(-1,0)$ 得
$$
r_1=\frac12,\qquad r_2=\frac1{16},\qquad \rho=\frac12.
$$
满足命题 6.8 中 $|\rho|<1$ 的条件，故
$$
w_1=\frac{1/2-(1/2)(1/16)}{1-1/4}=\frac58,\qquad
w_2=\frac{1/16-(1/2)(1/2)}{1-1/4}=-\frac14.
$$
预测为 $\frac58 Z((1,0))-\frac14 Z((2,0))$，误差方差为
$$
1-\frac58\cdot\frac12-\left(-\frac14\right)\frac1{16}=\frac{45}{64}.
$$
只用第一站时，权重 $a$ 的误差方差为 $1-2a(1/2)+a^2=(a-1/2)^2+3/4$，最小值是 $3/4$。加入第二站减少的误差方差为 $3/4-45/64=3/64$。

记 $Y_i=Z(s_i)$，并令 $R=Y_2-\frac12Y_1$。由 $\operatorname{Cov}(Y_2,Y_1)=1/2$ 和 $\operatorname{Var}(Y_1)=1$，可知 $\operatorname{Cov}(R,Y_1)=0$。虽然 $Y_2$ 与目标正相关，扣除第一站的线性贡献之后却有
$$
\operatorname{Cov}(R,Y_0)=\frac1{16}-\frac12\cdot\frac12=-\frac3{16}.
$$
把预测写成 $(w_1+\frac12w_2)Y_1+w_2R$，由于 $Y_1$ 和 $R$ 不相关，最小化误差方差时，$R$ 的系数单独由 $\operatorname{Cov}(R,Y_0)/\operatorname{Var}(R)$ 决定。这里 $\operatorname{Var}(R)=3/4$，所以该系数为 $-1/4$。负号来自第二站提供的剩余信息，而不是它与目标的原始相关。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1　题解。** 锚点两侧的协方差为零；同侧的协方差为 $2\kappa\min(|s|,|t|)$。因此所求矩阵是
$$
\kappa\begin{pmatrix}
4&2&0&0\\
2&2&0&0\\
0&0&2&2\\
0&0&2&6
\end{pmatrix}.
$$
展开目标协方差，第一项为 $K_0(1,3)=2\kappa$，两个跨侧交叉项都为零，最后一项为 $K_0(-2,-1)=2\kappa$，故共为 $4\kappa$。改用 $o=2$ 不会改变两个零和差值的协方差：按定理 7.2 后的四点公式，
$$
\gamma(1-(-1))+\gamma((-2)-3)-\gamma(1-3)-\gamma((-2)-(-1))
=\kappa(2+5-2-1)=4\kappa.
$$
这个公式完全没有锚点项。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2　题解。** 按相同站位给下标分组，令 $A_\ell$ 为第 $\ell$ 组系数和。则半变异二次型为
$$
\tau^2\sum_{\ell\ne m} A_\ell A_m
=\tau^2\left(\left(\sum_\ell A_\ell\right)^2-\sum_\ell A_\ell^2\right).
$$
若全部系数和为零，就等于 $-\tau^2\sum_\ell A_\ell^2\le0$。站位互异时组只有单个下标，任何非零零和向量给出严格负值。对候选协方差 $C=v-\gamma$，一般二次型变为
$$
(v-\tau^2)\left(\sum_\ell A_\ell\right)^2+\tau^2\sum_\ell A_\ell^2.
$$
当 $v\ge\tau^2$ 时它总非负。若 $v<\tau^2$，取 $n$ 个互异站和全一系数，得到 $(v-\tau^2)n^2+\tau^2 n$，充分大 $n$ 时为负。最低方差就是 $v=\tau^2$。任意非零位移的差值方差都是 $2\tau^2$，即使位移趋近零也不趋零，故均方连续性不成立。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3　题解。** 由 $\operatorname{Cov}(X)=I$，有
$$
\operatorname{Cov}(W(s),W(t))=2\sigma^2(s-o)\cdot(t-o)
=\sigma^2\big(\|s-o\|^2+\|t-o\|^2-\|s-t\|^2\big).
$$
因而半变异是 $\gamma(h)=\sigma^2\|h\|^2$。若 $\sum_i a_i=0$，则 $\sum_i a_i W(s_i)=\sqrt2\,\sigma(\sum_i a_i s_i)\cdot X$，方差为 $2\sigma^2\|\sum_i a_i s_i\|^2$，恰在 $\sum_i a_i s_i=0$ 时消失。例如在一维的站 $0,1,2$ 取 $(1,-2,1)$，和与加权站位都为零。即使单步差值的方差非零，这个二阶差值也为零；严格性在平方模型上失效。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4　题解。** 先设 $\gamma$ 条件负定。给定有限组站，定理 7.2 的锚定矩阵半正定，所以可写 $K_o(s_i,s_j)=z_i\cdot z_j$，其中 $z_i$ 是有限维实向量。对整数 $m\ge1$，把各 $m$ 重坐标乘积排成向量；其 Gram 矩阵正是逐元素幂 $[K_o(s_i,s_j)^m]$，故半正定。$m=0$ 时取全 $1$ 矩阵也是半正定。指数的级数系数 $t^m/m!$ 非负，而有限矩阵中每个级数收敛。因此 $[e^{tK_o(s_i,s_j)}]$ 半正定。由
$$
e^{-t\gamma(s_i-s_j)}
=e^{-t\gamma(s_i-o)}e^{tK_o(s_i,s_j)}e^{-t\gamma(s_j-o)},
$$
在对应二次型中只需将每个系数 $a_i$ 换成 $a_i e^{-t\gamma(s_i-o)}$，即可得到所需非负性。

反过来，设对所有 $t>0$ 指数核都半正定。只取任意零和向量 $a$，再将二次型除以 $t$。各项展开为 $1-t\gamma(s_i-s_j)+o(t)$，而常数项因系数和为零而消失。有限个位置允许逐项取极限，所得 $-\sum_{i,j} a_i a_j\gamma(s_i-s_j)$ 必非负。这正是条件负定。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5　题解。** 任一向量写为 $b e+u$，$b\in\mathbb R,u\in H$。其二次型为
$$
b^2(nv-e^{\mathsf T}\Gamma e)-2b\,u^{\mathsf T}g+u^{\mathsf T}Lu .
$$
条件负定保证 $L$ 半正定。若存在 $u_0\in\ker L$ 使 $u_0^{\mathsf T}g\ne0$，取 $b=1,u=t u_0$ 并让 $t$ 趋向适当的无穷方向，二次型趋于负无穷，故任何 $v$ 都不行。反过来，若 $g\perp\ker L$，由实对称矩阵的正交对角化，$g$ 属于 $L$ 在 $H$ 上的像，取 $w\in H$ 使 $Lw=g$。这样二次型可重写为
$$
(u-bw)^{\mathsf T}L(u-bw)+b^2(nv-e^{\mathsf T}\Gamma e-w^{\mathsf T}g).
$$
第一项非负且可由 $u=bw$ 取到零。因此最低 $v=(e^{\mathsf T}\Gamma e+w^{\mathsf T}g)/n$，它不依赖于所选的 $w$，因为任意两个解之差在 $\ker L$。

对 $0,1,2$ 三站，$\Gamma(1,-2,1)^{\mathsf T}=(2,2,2)^{\mathsf T}$。所以 $u=(1,-2,1)^{\mathsf T}\in H$，且 $Lu=0$，但 $u^{\mathsf T}g=u^{\mathsf T}\Gamma e=2\sqrt3\ne0$。于是即使只需兼顾这三站，也没有常数 $v$ 能使 $v-\gamma$ 成为合法协方差；锚定核却由定理 7.2 保证合法。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1　题解。** 给最右站权重 $1$、其余权重 $0$，显然符合常数无偏约束。对任意观测站 $s_i\le R<x$，
$$
g_i-(\Gamma w)_i=\kappa[(x-s_i)-(R-s_i)]=\kappa(x-R).
$$
因此与定义中的常数列配合取 $\lambda=\kappa(x-R)$ 即可满足增广方程。最小误差为 $g^{\mathsf T}w+\lambda=2\kappa(x-R)$，也正好等于最近一站与目标之间的差值方差。由幂半变异的严格性和站位互异，这个权重唯一。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2　题解。** 在两个观测站，趋势向量都是 $(1,0)^{\mathsf T}$，所以 $F^{\mathsf T}w=(w_1+w_2,0)^{\mathsf T}$。目标 $(1,1)$ 的趋势向量是 $(1,1)^{\mathsf T}$，不可行；目标 $(0,1)$ 则只要求权重和为 $1$。后者的半变异列向量为 $g=(1,1)^{\mathsf T}$，$\Gamma$ 对角为零、非对角为 $2$。取 $w=(1/2,1/2)^{\mathsf T}$，便有 $\Gamma w=g$。增广方程要求 $\lambda_1=0$，但 $F$ 第二列为零，故 $\lambda_2$ 任意。由严格条件负定，权重仍然唯一，且 $E(w)=g^{\mathsf T}w+f_0^{\mathsf T}\lambda=1$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3　题解。** 在锚点 $0$，按练习 7.3 可取 $W(s)=\sqrt2\,sX$，其中 $X$ 中心化且方差为 $1$。更一般地，定理 7.2 表明任何锚定模型的零和组合都有相同方差。记三站权重为 $(w_0,w_1,w_2)$，要求其和为 $1$；于是误差方差是
$$
2(w_1+2w_2-3/2)^2.
$$
该式能取到零，且所有最优权重恰满足 $w_1+2w_2=3/2$。令 $w_2=t$，得全部解
$$
(w_0,w_1,w_2)=(-1/2+t,\ 3/2-2t,\ t),\qquad t\in\mathbb R.
$$
例如 $(0,1/2,1/2)$ 和 $(1/4,0,3/4)$ 互不相同。两者的误差方差都为零，误差均值也为零，因此两者都几乎处处等于目标值，自然给出同一预测。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4　题解。** 令右站权重为 $u$，左站为 $1-u$。有 $g=(1,3)^{\mathsf T}$、$\Gamma$ 的非对角元为 $4$，观测噪声另贡献 $2(1-u)^2$。从命题 8.4 得
$$
E_D(u)=2(1+2u)-8u(1-u)+2(1-u)^2=4-8u+10u^2
=10(u-2/5)^2+12/5.
$$
故左、右站最优权重分别为 $3/5,2/5$，最小误差为 $12/5$。若左站也无噪声，去掉最后的方差项，所得 $2-4u+8u^2$ 的最小点是 $u=1/4$，最小值为 $3/2$。左站更近但变吵后，最佳预测把更多权重放到右站，总的最小误差仍上升。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5　题解。** 设权重依次为 $a,b,c$。无偏条件是 $a+b+c=1$、$b+3c=4$，即 $a=-3+2c,\ b=4-3c$。锚点取 $0$，记
$$
\Delta_1=W(1)-W(0),\quad
\Delta_2=W(3)-W(1),\quad
\Delta_3=W(4)-W(3).
$$
定理 7.2 的差值公式给出方差依次 $2\kappa,4\kappa,2\kappa$；各区间的内部不交，代入同一定理后的四点公式得到两两协方差均为零。例如 $\operatorname{Cov}(\Delta_2,\Delta_3)=\kappa(0+3-1-2)=0$。中心误差展开为
$$
(b+c-1)\Delta_1+(c-1)\Delta_2-\Delta_3.
$$
代入 $b=4-3c$，误差方差为
$$
2\kappa\big[(3-2c)^2+2(c-1)^2+1\big]
=2\kappa\big[6(c-4/3)^2+4/3\big].
$$
所以唯一最优权重为 $(-1/3,0,4/3)$，误差方差为 $8\kappa/3$。只对未知常数无偏时，练习 8.1 给出用最右站 $3$ 外推到 $4$，误差方差为 $2\kappa$。它的斜率项均值并不无偏；要求对任意斜率也成立，相当于缩小了可行集合，所以增加了误差。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 每个相邻差的方差为 $2\sigma^2$，所以经验半变异的均值为 $\sigma^2$。相邻两个差共用中间站，协方差为 $-\sigma^2$；间距至少为二的两个差独立。式（9.4）给
$$
\operatorname{Var}(\widehat\gamma)=
\frac{4m\sigma^4+2(m-1)\sigma^4}{2m^2}
=\frac{(3m-1)\sigma^4}{m^2}.
$$
从 $\operatorname{Var}(\widehat\gamma)=2\sigma^4/m_{\rm eff}$ 得 $m_{\rm eff}=2m^2/(3m-1)$。若误认为差彼此独立，会得到 $2\sigma^4/m$，对 $m>1$ 低估方差。$m$ 增大时，真实方差约为这个误算值的 $3/2$ 倍。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 对任意起点，位移 $h$ 的差恰为 $hZ$。两对差分别是 $Z$ 和 $3Z$，因此 $\widehat\gamma=(Z^2+9Z^2)/4=(5/2)Z^2$。它的均值是 $5/2$、方差为 $(5/2)^2\cdot2=25/2$。而真半变异 $\gamma(h)=h^2/2$，在代表位移 $2$ 处等于 $2$，所以分格偏差为 $1/2$。改变起点不会改变这两份差，因为全场都由同一个随机斜率控制；新增的不同端点不见得添加一个新随机方向。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 写差为 $D$，其方差为 $v=2\gamma(h)>0$。反方向的差是 $-D$；两对的经验估计 $(D^2+(-D)^2)/4=D^2/2$，与原来完全一样。协方差矩阵是 $\begin{pmatrix}v&-v\\-v&v\end{pmatrix}$，平方项的和为 $4v^2$，所以 $m_{\rm eff}=2^2v^2/(4v^2)=1$。式（9.4）给出的方差仍为 $v^2/2=2\gamma(h)^2$。一份差再写一遍，即使方向相反，也没有新增任何估计信息。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 同站的两次读数共享真值 $X(s)$，相减后只剩两个独立的误差之差，方差为 $2\tau^2$，半方差为 $\tau^2$。与另一站相减时，还要加入真场的空间差 $X(s+h)-X(s)$；它和误差差不相关，方差为 $2\gamma(h)$，所以总半方差是 $\gamma(h)+\tau^2$。分别平均同站重复配对和不同站配对，可在期望意义下瞄准误差尺度与含误差的空间半变异。若两类配对共享一份读数，它们的波动仍可能相关，不能把由此作出的两种估计视为独立。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 差 $D_j=X_{j+1}-X_j$ 展开为 $Z_{j+1}-Z_j/2-Z_{j-1}/2$。直接按共享的 $Z$ 配对，得到 $c(0)=3/2,\ c(1)=-1/4,\ c(2)=-1/2$，负滞后取对称值，绝对滞后大于二时为零。均值为 $c(0)/2=3/4$。对 $m$ 对相邻站，式（9.4）给
$$
\operatorname{Var}(\widehat\gamma)
=\frac{m(9/4)+2(m-1)(1/16)+2(m-2)(1/4)}{2m^2}
=\frac{23m-9}{16m^2}.
$$
所以 $m$ 乘方差的极限为 $23/16$。它包含两档非零的差相关，不能只用单个差的方差算出。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** $R=I_4$ 时广义最小二乘是普通平均，$\widehat\beta=5/2$。残差为 $(-3/2,-1/2,1/2,3/2)$，故 $S=5$。最大似然尺度估计 $S/n=5/4$，REML 尺度估计 $S/(n-p)=5/3$。只有一个未知截距，图中四条读数减去一个趋势方向后，剩下三个对比坐标，所以 $S/\sigma^2$ 使用三自由度卡方。二者不同不是舍入造成，而是是否按剩余自由度估计尺度。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** $K^{\mathsf T}R_\rho K=1-\rho$，所以单个对比 $(Y_1-Y_2)/\sqrt2$ 的方差是 $\sigma^2(1-\rho)$。令 $d=(y_1-y_2)/\sqrt2\ne0$。对于每个 $\rho$，把对比模型的方差 $\sigma^2(1-\rho)$ 取为 $d^2$ 都能达到相同的最大似然，即取 $\widehat\sigma^2=d^2/(1-\rho)$。因此将尺度剖面化后，似然不再随 $\rho$ 变；这一条对比只能告诉我们组合量 $\sigma^2(1-\rho)$，无法把两个参数各自从同一条对比中分开。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** $G=1+1/2+1/4=7/4$，$F^{\mathsf T}R^{-1}y=1+3/2+5/4=15/4$，故 $\widehat\beta=15/7$。又 $y^{\mathsf T}R^{-1}y=47/4$，所以
$$
S=\frac{47}4-\frac{(15/4)^2}{7/4}=\frac{26}7.
$$
两尺度估计为 $S/3=26/21$ 与 $S/2=13/7$。按给定的两列 $K$ 计算，$D$ 的对角为 $3/2,19/6$，非对角为 $-1/\sqrt{12}$，故 $\det D=19/4-1/12=14/3$。另一边是 $\det R\cdot G/(F^{\mathsf T}F)=8(7/4)/3=14/3$，公式得到核对。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 此时 $F=\mathbf1$、$R=I_n$、$r=0$、$r_0=f_0=1$，所以 $G=n,d=1$，预测值 $\widehat T=\overline Y$，$v_\star=1+1/n$。用 $s^2=\sum_i(Y_i-\overline Y)^2/(n-1)$ 作尺度估计，得到以 $\overline Y$ 为中心的 $t_{n-1}$ 预测区间，标准误为 $s\sqrt{1+1/n}$。其中 $1/n$ 才是样本均值估计共同均值的方差因子；前面的 $1$ 是将来那个独立观察值自身的波动，必须保留。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 有 $G=2$、$\widehat\beta=3$、$d=1-1/2=1/2$，所以 $\widehat T=(1/2)2+(1/2)3=5/2$。剩余方差因子为
$$
v_\star=1-1/4+(1/2)^2/2=7/8 .
$$
$S=(2-3)^2+(4-3)^2=2$，而 $\nu=1$，故预测标准误为 $\sqrt{2\cdot7/8}=\sqrt7/2$，使用 $t_1$ 的分位数。若 $r$ 是由这两条观测再拟合出来的，预测误差不再是以固定线性系数表达的高斯余量，和误差对比的独立性也不再由此证明保证；因此不能仍以同样证明得到精确的 Student 枢轴。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 训练向量 $(Y_1,Y_3)$ 的协方差为 $\bigl(\begin{smallmatrix}1&1/4\\1/4&1\end{smallmatrix}\bigr)$，与中点的交叉协方差为 $(1/2,1/2)$。由对称性，解条件预测的线性方程得到两权重均为 $(1/2)/(1+1/4)=2/5$，点预测为 $(2/5)(1+4)=2$。残差为 $3-2=1$，方差为 $1-(1/2)(2/5)-(1/2)(2/5)=3/5$。也可以直接将行向量 $(-2/3,5/3,-2/3)$ 乘上 $\Sigma$，得到第二个标准基行向量，知道它正是 $Q$ 的第二行。故 $[Qy]_2=5/3$、$Q_{22}=5/3$，代入命题 11.1 同样得到残差 $1$、方差 $3/5$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** $P=\tfrac12(I-\mathbf 1\mathbf 1^\top/4)$。全样本均值为 $5$，故 $(Py)_4=(10-5)/2=5/2$，$P_{44}=3/8$。留一残差为 $20/3$，方差为 $8/3$。直接用训练点均值 $(1+3+6)/3=10/3$，残差也是 $10-10/3=20/3$；由于末读数和前三点独立，其方差与训练均值的方差相加，得 $2+2/3=8/3$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** 训练点均值 $(6+10)/2=8$，两个误差为 $(1-8,3-8)=(-7,-5)$。两个预测都减去同一个训练均值，其方差 $2/2=1$ 被加到两项之间的协方差上，因此误差协方差为 $\bigl(\begin{smallmatrix}3&1\\1&3\end{smallmatrix}\bigr)$。用定理 11.2，$P_{II}=\bigl(\begin{smallmatrix}3/8&-1/8\\-1/8&3/8\end{smallmatrix}\bigr)$，其逆正好是此矩阵；乘上 $(Py)_I=(-2,-1)^\top$ 确为所求误差向量。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 若写 $\beta=(\beta_0,\beta_1)^\top$，首点均值为 $\beta_0+\beta_1$，后三点都只有 $\beta_0$。训练读数的分布完全不随 $\beta_1$ 改变，所以任何其期望存在的预测器都不能对任意 $\beta_1$ 无偏地预测首点（不仅线性预测不行）。矩阵里 $F_J$ 的第二列为零，且 $Pe_1=0$，故 $P_{11}=0$；删除公式给不出斜率任意时的有限最优无偏误差方差。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** $P=\sigma^{-2}(I-\mathbf1\mathbf1^\top/n)$，每个对角元都是 $(n-1)/(n\sigma^2)$，每个非对角元都是 $-1/(n\sigma^2)$。把所有标准化误差的协方差 $D^{-1/2}PD^{-1/2}$ 展开，得到相关系数 $-1/(n-1)$。当 $n=2$，第一折误差是 $Y_1-Y_2$，第二折正好是其相反数，标准化后仍完全负相关。即使样本本身独立，验证误差的独立性也不会凭空产生。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 中点的度为 $2$，条件精度 $Q_{22}=2(1+2)=6$，每个相邻项 $Q_{21}=Q_{23}=-2$。在给定两端后，中点的条件均值为 $(2\cdot1+2\cdot2)/6=1$，故条件律是 $N(1,1/6)$。两端没有边，$Q_{13}=0$，因而给定中点时独立。条件于哪个坐标会影响对“独立”的判断。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 以两端为 $A$、中点为 $B$，有 $Q_{AA}=\tau(\kappa+1)I_2$、$Q_{BB}=\tau(\kappa+2)$、$Q_{AB}=-\tau(1,1)^\top$。故边缘精度为
$$
\tau\begin{pmatrix}
\kappa+1-1/(\kappa+2)&-1/(\kappa+2)\\
-1/(\kappa+2)&\kappa+1-1/(\kappa+2)
\end{pmatrix}.
$$
非对角元严格为负，其逆的非对角元为正，两端边缘相关。给定中点时精度直接是 $Q_{AA}$，对角矩阵说明条件独立。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 图有三个连通分量 $\{1,2\},\{3,4\},\{5\}$，每个分量的常数向量给一个独立的零方向，所以零空间维数为 $3$。施加分量内的和为零后，$X_5=0$，第一个分量可用单位向量 $(1,-1)/\sqrt2$ 的坐标 $U$ 表示，$U\sim N(0,1/(2\tau))$，因为该方向的 Laplacian 特征值是 $2$。$X_1=U/\sqrt2$，故方差为 $1/(4\tau)$。这不是无约束奇异矩阵在全空间上的普通逆。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** $H=(1,0)$、$R=1$。后验精度为 $\bigl(\begin{smallmatrix}3&-1\\-1&2\end{smallmatrix}\bigr)$，其逆为 $\tfrac15\bigl(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\bigr)$。将该逆乘上信息向量 $(3,0)^\top$ 得到后验均值 $(6/5,3/5)^\top$。虽然新增的精度项只在第一个对角元，求均值要解耦合的方程；也可以直接检查后验条件均值 $\mathbb E[X_2\mid X_1,Y]=X_1/2$，对 $X_1$ 取后验期望即得 $3/5$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 三种情形都要求对角为 $(1,1/2)$，且非对角项分别为 $-\beta_{12}$ 和 $-\beta_{21}/2$。第一种对称且行列式为 $1/4>0$，所以正定，协方差为 $\bigl(\begin{smallmatrix}2&2\\2&4\end{smallmatrix}\bigr)$。第二种非对角项分别为 $-1/2$ 与 $-3/4$，根本不对称，不存在所求精度矩阵。第三种虽然对称，但行列式为 $1/2-1=-1/2<0$，故也不可能来自非退化联合高斯。

</div>

## 第十三章　在同一条线上加密观测，究竟多知道了什么

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解。** $\rho=e^{-\kappa\Delta}=1/2$，创新方差为 $3(1-1/4)=9/4$，局部尺度为 $\theta=3\cdot2=6$。相邻差为 $(\rho-1)X_{t_i}+\xi_i$，两项不相关，其未条件化方差为 $(1/2-1)^2\cdot3+9/4=3$。也可直接算为 $2a(1-\rho)=3$。创新是减去条件预测 $\rho X_{t_i}$ 的误差，相邻差却减去 $X_{t_i}$ 本身，所以还有前一点乘系数所引入的波动。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解。** 各段布朗增量独立且为 $N(0,\Delta_i)$，平方的期望和方差分别为 $\Delta_i,2\Delta_i^2$。因此总期望是 $\sum_i\Delta_i=T$，总方差为 $2\sum_i\Delta_i^2\le2|\mathcal P|\sum_i\Delta_i=2T|\mathcal P|$。只要分割序列满足 $\sum_n|\mathcal P_n|<\infty$，对每个正门槛，Chebyshev 概率可求和；对门槛 $1/j$ 依次使用 Borel–Cantelli，即得几乎必然收敛。二进等分满足此条件。网格最长间隔单凭趋零已足以给依概率收敛。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解。** $\theta>0$，$\widehat\theta_n/\theta\to1$ 依概率；由式（13.4）与 Slutsky 定理，
$$
\frac{\sqrt n(\widehat\theta_n-\theta)}{\sqrt2\,\widehat\theta_n}\Rightarrow N(0,1).
$$
令 $z=z_{1-\alpha/2}$，将标准化量绝对值不超过 $z$ 的事件整理为
$$
\left[\widehat\theta_n(1-z\sqrt{2/n}),\
      \widehat\theta_n(1+z\sqrt{2/n})\right]\ni\theta .
$$
标准正态分布在 $\pm z$ 处连续，所以覆盖率趋于 $1-\alpha$，而非对每个 $n$ 都等于它。下端若为负，可以与正参数域相交，不改变对正真值的包含事件。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解。** 对上一章的协方差积分分部积分，得到
$$
\operatorname{Var}\!\left(\frac1T\int_0^T X_t^2dt\right)
=\frac{4a^2}{T^2}
\left[\frac{T}{2\kappa}-\frac{1-e^{-2\kappa T}}{4\kappa^2}\right].
$$
乘上 $T/a^2$ 后，第一项给 $2/\kappa$，第二项趋于零。因此延长 $T$ 时，平均平方的方差缩小为 $T^{-1}$ 量级；对任何固定的 $T>0$，原积分有严格正的方差，在同一条有限路径上无限加密并不能让它消失。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解。** 写 $E_i=\eta_{i+1}-\eta_i$。$\mathbb E E_i^2=2\tau^2$；相隔至少两步的 $E_i^2$ 使用互不相交的噪声变量而独立。因四阶矩有限，$\operatorname{Var}(n^{-1}\sum_i E_i^2)=O(1/n)$，故该平均依 $L^2$ 趋于 $2\tau^2$。而 $n^{-1}\sum_i(\Delta X_i)^2\to0$ 依概率，由定理 13.2 可知原平方和依概率有界。交叉平均 $n^{-1}\sum_i E_i\Delta X_i$ 的绝对值至多是两份平方平均的几何平均，从而依概率趋零。最后，
$$
\frac1n\left(\frac1{2T}\sum_i(\Delta Y_i)^2\right)\longrightarrow\frac{\tau^2}T
$$
依概率成立。因此未经调整的估计量按线性量级发散，测点越密也无法自行除去固定测量噪声。

</div>

## 第十四章　两种协方差在同一段连续记录上能否分辨

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解。** 三组乘积分别为 $2,2,3$。前两组等价；第三组分别与前两组奇异。可测读数是在 $[0,T]$ 的二进网格上，平方增量和除以 $2T$ 的极限（在极限不存在的路径上任意指定一个额外值）。上述三种模型下，依次几乎必然读出 $2,2,3$，所以不能用这个读数区分前两组，却可以区分第三组与另外任一组。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解。** 对 $M>0$ 拆分积分，$Q(A_n)=\mathbb E_P[L\mathbf1_{A_n}]\le M P(A_n)+\mathbb E_P[L\mathbf1_{\{L>M\}}]$。固定 $M$ 取上极限，前项为零；然后令 $M\to\infty$，后项因 $L$ 可积而趋零。对估计量 $U_n$，可取 $A_n=\{|U_n-c|>\varepsilon\}$，便得到从 $P$ 依概率收敛到 $Q$ 依概率收敛的传递。证明只用了这些事件在同一路径空间上可测，不需要它们独立，也不需要各轮网格嵌套。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解。** 记 $\nu=\sqrt{2\theta}$。取 $h_t=(X_t/\nu)\mathbf1_{\{t\le\tau_R\}}$，权重是
$$
\exp\!\left(
\int_0^{T\wedge\tau_R}\frac{X_t}{\nu}\,dB_t-
\frac12\int_0^{T\wedge\tau_R}\frac{X_t^2}{\nu^2}\,dt\right).
$$
新噪声 $B'=B-\int h\,dt$，故把 $dB=dB'+h\,dt$ 代回，会给原漂移加上 $+X_t\,dt$，把 $-2X_t$ 改成 $-X_t$。截停后 $h$ 有确定的界 $R/\nu$；若去掉截停，$X$ 没有统一确定界，不能直接使用有界版本。另一个定理若能控制无界倾斜，是额外工作，不是这项代数替换已经证明的结论。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解。** 四阶配对消掉均值乘积后，留下 $a^2(\rho^{2k}+\rho^{|k-1|+|k+1|})$。$k=0,1,2$ 时分别为 $a^2(1+\rho^2),2a^2\rho^2,2a^2\rho^4$。对所有 $k\ge1$，第二个指数都是 $2k$，所以
$$
\gamma_0+2\sum_{k\ge1}\gamma_k=
a^2\!\left(1+\rho^2+\frac{4\rho^2}{1-\rho^2}\right).
$$
均值方差为 $(\gamma_0+2\sum_{k=1}^{n-1}(1-k/n)\gamma_k)/n$；因这些 $\gamma_k$ 都非负，略去有限权重并延长求和给上界，常数就是上述表达式。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解。** 设 $A$ 是判为 $Q$ 的集合。两种犯错概率分别是 $P(A)$ 与 $Q(A^c)$，平均为 $\frac12\mathbb E_P[\mathbf1_A+L\mathbf1_{A^c}]$。对每条路径，两项择一取出的值至少是 $\min(1,L)$，所以它不小于 $\frac12\mathbb E_P\min(1,L)>0$。等价性保证 $L>0$ 几乎必然，故下界严格正；取 $A=\{L>1\}$ 还可以达到下界。由此可见，即使看整条连续路径，也不能在同一乘积的两个参数点之间都做到零错误。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** 两个轴因子的特征值分别是 $(3,1)$、$(3/2,1/2)$。逐对相乘再加一，得到 $11/2,5/2,5/2,3/2$，行列式为 $825/16$。最大特征值来自两个轴都选常数方向，即整张表同向变化的外积；规范化后它是每格都为 $1/2$ 的单位阵列方向，不是说每格自己的边际方差都等于 $11/2$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** $AY=\begin{pmatrix}5&8\\10&14\end{pmatrix}$，再乘右边的 $B^\top=B$ 得 $\begin{pmatrix}5&16\\10&28\end{pmatrix}$，所以目标向量是 $(5,10,16,28)^\top$。如果仍使用同一个按列展开的 $y=(1,3,2,4)^\top$，却左乘 $A\otimes B$，其块是 $2B,B,B,3B$，给 $(4,20,7,30)^\top$，并不相同。乘积交换只有配上相应的索引重新排列才是等价写法。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 无噪声且目标就是第 $j$ 个观测时，$c=Ke_j$、$s_0^2=K_{jj}$。求权重 $K^{-1}c=e_j$，于是预测为 $y_j$、方差为 $K_{jj}-e_j^\top K e_j=0$。加入训练测量噪声后，潜在目标与训练读数间的协方差仍是潜在场协方差的第 $j$ 列，不是含噪 $K$ 的第 $j$ 列。故不能再直接消成 $e_j$，仅知道一条噪声读数也没有精确知道潜在值。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 无噪声的 $mn$ 个特征值为 $\alpha_i\beta_j$，因此其全乘积为 $(\prod_j\beta_j)^m(\prod_i\alpha_i)^n=\det(B)^m\det(A)^n$，有零特征值也成立。有噪声时改成 $\prod_{i,j}(\alpha_i\beta_j+\sigma^2)$，不能只把两个因子的行列式单独相乘。正缩放使两个轴因子的特征值分别乘 $c$ 和除以 $c$，所以相乘再加同一个 $\sigma^2$ 后全部不变。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** $c=b_0\otimes a_0=(1,1,1,1)^\top$ 恰在两个轴都取常数的外积方向，$Kc=(11/2)c$。所以 $\widehat Z_0=c^\top y/(11/2)=20/11$，方差 $2-\|c\|^2/(11/2)=2-8/11=14/11$。与 $c$ 正交的三种谱分量不贡献这个目标的预测，即便观测本身在那些方向上不为零。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** 只看第一项的边际协方差是 $2$，正确边缘精度为 $1/2$。完整逆为 $\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$，截取左上是 $2/3$，对应条件协方差 $3/2$，也等于 $2-1\cdot(1/2)\cdot1$。条件协方差回答的是给定第二项值后剩下多少变化，而第二项在此实际未观测。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** $K_o w=(.8,1.6)^\top$，故 $r=(.2,.4)^\top$，$\|r\|^2=.2$。计算 $v(w)=2-2(1.2)+.96=.56$，取 $\mu=2,L=4$，两侧证书为 $[.56-.2/2,\ .56-.2/4]=[.46,.51]$。精确权重为 $(.5,.5)^\top$，方差 $2-(.5+1)=.5$，确在区间内。精确差 $.56-.5=.06$ 也等于 $.04/2+.16/4$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 精确预测 $w_*^\top y_o=.5$，试算预测 $w^\top y_o=.4$，绝对差 $.1$。残差边界为 $\sqrt{.2}\sqrt5/2=1/2$，比实际差保守。若允许的误差不小于 $1/2$，这个证书已足够停止；若允许误差更小，证书没有通过，但并没有证明实际误差一定超标，可继续迭代或改用更紧的方向性界。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** $E=(1/(2\sqrt2),1/(2\sqrt3))^\top$，所以 $e^2=\|E\|^2=1/8+1/12=5/24$。矩阵 $EE^\top$ 秩一，特征值为 $5/24$ 和零；预条件后的特征值为 $(1-5/24)^{-1}=24/19$ 和一。这正好同时达到命题上下界，因为不与交叉耦合对齐的一个方向的特征值等于一。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 两观测格点的方差都为 $2\cdot2+1=5$，交叉协方差为 $1\cdot1=1$，故 $K_o=\begin{pmatrix}5&1\\1&5\end{pmatrix}$。目标与两已观察点的协方差各为 $2$，潜在目标方差为 $4$。解 $K_o w=(2,2)^\top$ 得 $w=(1/3,1/3)^\top$。因此条件均值为 $4/3$、方差 $4-4/3=8/3$。预测新的一次独立带噪读数，条件均值仍是 $4/3$，且方差加一变为 $11/3$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** $\nu=\alpha-d/2=1$。代入得 $C(0)=\Gamma(1)/[(4\pi)\Gamma(2)\cdot1\cdot2^2]=1/(16\pi)$。一次均方导数要求 $\nu>1$，这里等于一，高频径向积分为 $\int^\infty r^{-1}\,dr$ 的阶，故不存在一次均方导数。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 按约定将积分分正负两半，$\widehat{e^{-\kappa|\cdot|}}(\xi)=(\kappa+i\xi)^{-1}+(\kappa-i\xi)^{-1}=2\kappa/(\kappa^2+\xi^2)$。与协方差谱比较可得 $C(h)=(2\kappa\tau^2)^{-1}e^{-\kappa|h|}$。相关长度按 $1/\kappa$ 变化；若固定 $\tau$，同时方差也按 $1/\kappa$ 变化。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 此时高频谱约为 $r^{-3}$，三维球层的体积权重为 $r^2\,dr$，故方差的高频部分像 $\int_1^R dr/r=\log R$ 一样发散。测试函数不同：$A^{-\alpha/2}f$ 的谱是 $\hat f(\xi)(\kappa^2+\|\xi\|^2)^{-\alpha/2}$，后者乘子有界而 $\hat f\in L^2$，所以它仍在 $L^2$，白噪声积分可以定义。有限的是平滑后的测试量，不是原场的点值。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** $\nu=5/2-1=3/2$，故一次均方导数存在，而二次不存在。直接看积分，一阶导数谱权乘 $r^2$，高频径向幂次是 $1+2-5=-2$；二阶乘 $r^4$，幂次变成 $1+4-5=0$。沿坐标轴的必要性可在 $|\xi_j|$ 与 $r$ 同阶的一块球面方向区域上检查，而不是要求所有方向都给同样下界。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 在谱积分里令 $\xi=\kappa z$，体积元乘 $\kappa^d$，谱因子乘 $\kappa^{-2\alpha}$，相位的位移变为 $\kappa h$。因此 $C_\kappa(h)=\kappa^{d-2\alpha}C_1(\kappa h)=\kappa^{-2\nu}C_1(\kappa h)$（两者用同一 $\tau$）。把可变化的 $\tau$ 也考虑进去，方差比例取决于 $\tau^{-2}\kappa^{-2\nu}$，所以要让 $\tau\kappa^\nu$ 为常数，即 $\tau\propto\kappa^{-\nu}$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 有 $N^d$ 格，正确噪声积分的方差为 $\ell^{2d}N^d\ell^{-d}=L^d$。若误设每格方差为一，同一固定网格上的场协方差会乘 $\ell^d$。当 $\alpha>d/2$ 时，原正确尺度下的方差趋于有限正值，所以误设的协方差使点方差趋于零。提高格点密度不能补回错误的噪声单位。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 在给定的单位下，$A_\ell u_i=3u_i-u_{i-1}-u_{i+1}$，且 $Q=A_\ell$，所以对角元 $3$、两个邻居各为 $-1$、其余为零。对高斯密度中所有含 $u_i$ 的项配平方，给出条件均值 $(u_{i-1}+u_{i+1})/3$，条件方差为 $1/3$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 这时 $Q=A_\ell^2$。重复作用时停在原点的系数为 $3^2+1+1=11$；走一步左右邻居各得 $3(-1)+(-1)3=-6$；走两步同向的系数为 $(-1)^2=1$。故仅距离零、一、二有非零元，行中最多五个非零位置，与总格点数无关。条件均值虽可含第二邻居的负系数，但判别独立性只需要看它是否为零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 此时 $\ell=1$，$k=0$ 的特征值恒为 $\kappa^2$，$k=1$ 给 $\kappa^2+4\sin^2(\pi/4)=\kappa^2+2$。若保持 $L=4$ 加密，第二项为 $4(N/4)^2\sin^2(\pi/N)$，趋于 $\pi^2/4$，所以极限特征值是 $\kappa^2+\pi^2/4$。常数模态无差分能量，因此其特征值不受网格间距影响。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 在 $d=2$ 时，高频协方差级数可求和的条件为 $\alpha>1$。故 $\alpha=2$ 的点方差有有限周期极限，$\alpha=1$ 在边界发散；后者的高频频率壳贡献为调和级数的阶。另一方面，两者的 $\alpha$ 都是正整数，精度是局部椭圆矩阵的一次或二次幂，分别只连一步或两步图邻域。有限网格的稀疏性和细网格点方差的存在是两件事。

</div>


## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

条件于 $L$，不同点的二阶积分系数是 $L^2$，去掉条件得到系数 $\mathbb E L^2=\lambda^2+v$，所以 $g(h)=1+v/\lambda^2$。代入 (19.2) 得
$$
\operatorname{Cov}(N(A),N(B))
=\lambda|A\cap B|+v|A||B|.
$$
也可对条件协方差与条件均值应用全协方差公式，得到同样两项。两窗远到不重叠时，第一项消失，但第二项不随间距衰减；它来自两窗共享同一个随机强度，并非一边的点直接引起另一边的点。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

两个点的位移为 $(2,1)$（反向为 $(-2,-1)$），恰落在闭圆盘边界。两个方向的交面积同为 $(4-2)(3-1)=4$，两项各贡献 $1/4$，所以校正值为 $1/(2\lambda^2)$。直接归一时，两点仍有两个有序对，但分母为 $\lambda^2|W|=12\lambda^2$，结果是 $1/(6\lambda^2)$。这个样本里权重变成三倍，恰是总面积与该位移的重叠面积之比。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

长边方向的最大圆盘位移只有 $\sqrt2<3$，不被裁掉；短边方向要求 $|h_2|<1$。因此按定理 19.3 与 $g=1$，期望为
$$
\int_{-1}^1 2\sqrt{2-y^2}\,dy
=2\big[y\sqrt{2-y^2}/2+\arcsin(y/\sqrt2)\big]_{-1}^{1}
=2+\pi .
$$
它比目标 $2\pi$ 少 $\pi-2$；短边方向上圆盘被 $h_2=1$ 与 $h_2=-1$ 切去两块圆帽，且这些位移的交面积为零，无法用观察到的点对补偿。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

代入 $n/|W|$ 的权重系数是 $|W|^2/n^2$；它等于推论 19.4 的因子乘 $(n-1)/n$。因此 $n=4$ 时两个条件均值分别为 $(3/4)\pi r^2$ 与 $\pi r^2$。若后者在 $n=0,1$ 强行定义为零，给定任何 $n\ge2$ 的均值仍是 $\pi r^2$，用全期望得到无条件均值为
$$
[1-e^{-\lambda|W|}(1+\lambda|W|)]\pi r^2 .
$$
小窗内很可能连两个点都没有，报告这种信息缺失与声称无偏是两件事。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

平移 $a$ 等于把 $U$ 改成逐坐标取小数部分的 $U+a$，该变量仍在单位方格均匀。对有界集 $A$，用平移后的方格覆盖全平面，
$$
\mathbb E N(A)=\sum_{k\in\mathbb Z^2}\int_{[0,1)^2}\mathbf1_A(u+k)\,du=|A| .
$$
取 $F(x,y)=\mathbf1_{[0,1)^2}(x)\mathbf1_{\{(1,0)\}}(y-x)$。每个配置的首项窗口恰一格点；该点右边一单位必有另一格点，故左边恒为一。右边若存在 Lebesgue 密度，单一点位移集合面积为零，积分必为零，矛盾。这个过程有二阶点对测度，但不具备本章所用的连续位移密度。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

由 $\lambda=\kappa m$ 得 $\lambda=2$。由 (20.2)，$g(h)$ 在零附近的极限为 $1+1/(2\pi)$；代入 $r=2,\sigma=1$ 得 $K(2)=4\pi+2(1-e^{-1})$。只把 Poisson 簇均值 $m$ 加倍，会把强度变成 $4$，但归一化点对相关和 $K$ 不变。此时同簇点对原始密度变为四倍，基准 $\lambda^2$ 也变为四倍。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

固定簇大小的 $b_2=m(m-1)$，Poisson 簇大小的 $b_2=m^2$，所以在相同 $\kappa,f$ 下，前者的二阶超额相关是后者的 $1-1/m$ 倍。再设每簇恰一个子点。对不相交窗口 $A_1,\ldots,A_k$，记 $w_i(z)$ 为从亲点 $z$ 落入 $A_i$ 的概率；该亲点对子点计数的概率生成因子是 $u(z)=1+\sum_i(s_i-1)w_i(z)$，其中 $s_i\in[0,1]$。只让有限窗 $W$ 的亲点参与，条件于其点数 $n$ 时因子积的期望为 $(|W|^{-1}\int_W u(z)\,dz)^n$。对 Poisson 点数求和得到 $\exp(\kappa\int_W(u(z)-1)\,dz)$。令 $W$ 增大全平面，子点数几乎必然有限的窗口中，概率生成函数用有界收敛取极限；由 $\int w_i=|A_i|$，结果是
$$
\prod_i\exp\big(\kappa|A_i|(s_i-1)\big).
$$
所以这些计数相互独立，且各自为强度 $\kappa$ 乘面积的 Poisson 分布。这里用的是每个亲点有且只有一次独立归属，而不只用了 $g=1$。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

条件于 $M$，保留数服从 $\operatorname{Bin}(M,q)$。一个指定子点保留的概率为 $q$，一对指定异点都保留的概率为 $q^2$，所以新簇大小满足 $m'=qm,\ b_2'=q^2 b_2$，且保留的偏移仍为密度 $f$ 的独立样本。新强度为 $q\lambda$，而 $b_2'/(\kappa(m')^2)=b_2/(\kappa m^2)$，故 $g,K$ 不变。保留过程的原始有序点对并没有不变，它们的期望变为 $q^2$ 倍；不变的是除过平方强度的相对密度。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

一维重叠长度为 $\ell(z)=(1-|z|)_+$，于是 $w_A(z)=\ell(z_1)\ell(z_2)$。一维三次幂积分是 $2\int_0^1(1-u)^3du=1/2$，故 $\int w_A(z)^3dz=1/4$。两模型的 $\Lambda$ 和 $b_2$ 一致，(20.3) 的前两项严格相消，第三项只留下 $\kappa(1-0)/4=\kappa/4$，Poisson$(1)$ 簇计数的三阶下降阶乘均值更大。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

(20.2) 的超额部分在无穷大趋于 $1/\kappa$；在零附近，$1-e^{-r^2/(4\sigma^2)}=r^2/(4\sigma^2)+O(r^4)$。因此
$$
\kappa=1/L,\qquad \sigma^2=L/(4a),\qquad m=\lambda L .
$$
若视野只覆盖很小半径，二阶展开主要给出 $a=1/(4\kappa\sigma^2)$，不能从这个主项分开两个参数；大半径还可能方向缺失、重叠权重很大，而且窗中点对彼此依赖。理论上由整条无误差曲线恢复参数，不是有限样本精度保证。

</div>


## 第二十一章

[返回本章](21_log_gaussian_cox_factorial_densities.md)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

两处强度的归一化因子给均值 $2,3$。各自的随机强度方差为 $2^2(e^v-1)=4$、$3^2(e^v-1)=9$，加上条件 Poisson 贡献得方差 $6,12$。强度乘积恒等于 $6e^{-v}=3$，所以跨区协方差 $3-2\cdot3=-3$（条件噪声协方差为零）。总点数均值 $5$、方差 $6+12-2\cdot3=12$。因此跨区负联系和总点数过度离散可以同时出现。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

三阶密度为 $3^3(2)(1/2)(3/2)=81/2$。若只乘前两个相关因子，就得到 $27$，少了 $27/2$，是正确值的 $2/3$。三项协方差分别为 $C_{12}=\log2$、$C_{13}=-\log2$、$C_{23}=\log(3/2)$。这里没有给对角方差，不能单靠三个数检验全场的正半定；题设已假定模型成立。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

第一个候选的对角 $\log g(x,x)=0$，所以每个位置的高斯方差只能为零；Cauchy–Schwarz 要求任意两个位置的协方差也为零，但 $x\ne y$ 时该候选给 $(x-y)^2>0$，矛盾。第二个候选可取 $Z(x)=(2x-1)Y$、$Y\sim N(0,1)$。它是连续退化高斯场，协方差正是 $(2x-1)(2y-1)$；放入本章构造便得到所需点对相关。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

给定随机强度，条件独立抽稀把 Poisson 强度换成 $p(x)\Lambda(x)$：例如对有限个不交区域的计数生成函数，每个候选点的条件因子由生成函数变为“不留”与“留”的加权和，从而 Poisson 指数里的强度乘 $p$。于是平均强度换成 $p\rho$，场 $Z$ 与 $C$ 不变，$g$ 仍为 $e^C$；第 $k$ 阶产物密度乘 $\prod_i p(x_i)$。若观测平均强度为 $r(x)>0$，可用 $p=1,\rho=r$，也可用 $p=1/2,\rho=2r$ 得到完全相同的保留强度图（取同一场 $Z$），所以未知保留概率时不唯一。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

条件 Poisson 的下降阶乘矩是条件强度的 $k$ 次方，故 $E N^{\underline k}=a^k\exp(v(k^2-k)/2)$。级数第 $k+1$ 项与第 $k$ 项之比为 $au e^{v k}/(k+1)\to\infty$，所以项不趋于零，对每个 $u>0$ 发散。每一固定阶都有限，只给出了有限的单项系数，没有给这些系数统一的指数增长界。实际上对 $u>0$，逐点二项式展开 $(1+u)^N$ 后非负求和，可用单调收敛看到 $E(1+u)^N$ 本身是无穷大。

</div>

## 第二十二章

[返回本章](22_log_gaussian_cox_palm_and_window_likelihood.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

任意两位置的场协方差都是 $v$，所以偏移 $B_{\mathbf x}(u)=kv$ 不随 $u$ 变化。Palm 强度为 $e^{kv}\Lambda$，平均强度 $\rho e^{kv}$，剩余点数均值 $\rho e^{kv}|D|$。对 $k\ge1$ 且 $|D|>0$，每条场路径上 $M=\rho |D|e^{U-v/2}>0$，所以 $e^{-e^{kv}M}<e^{-M}$；取期望得 Palm 空窗概率严格小。被抽取的原来 $k$ 个点没有算进剩余点数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$C(u,x)=ux$。单独抽到 $1$ 时偏移是 $u$，平均强度为 $\rho(u)e^u$；单独抽到 $-1$ 时偏移是 $-u$，平均强度为 $\rho(u)e^{-u}$。联合抽到两点时偏移完全抵消，余图的律等于背景图的律。也可直接检验 $\Lambda(1)\Lambda(-1)=\rho(1)\rho(-1)e^{-1}$ 是常数，因此点团权重为一。不过完整两点图还要求其余位置没有点，场权重还乘 $e^{-\int_W\Lambda}$，一般不为常数。例如取 $\rho=1$，当 $|Y|$ 增大时，上下对称的积分 $\int_{-1}^1e^{uY-u^2/2}du=2\int_0^1e^{-u^2/2}\cosh(uY)du$ 严格上升，此空白信息会压低大 $|Y|$ 的权重。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

场为零且没有 Palm 偏移，所以 $\rho^{(n)}=\rho^n$，$q^{!\mathbf x}(D)=e^{-\rho V}$。完整图密度 $j_{n,D}=\rho^n e^{-\rho V}$。在 $D^n$ 上积分并除以 $n!$ 得 $e^{-\rho V}(\rho V)^n/n!$；$n=0$ 相应直接为零计数概率 $e^{-\rho V}$。即便背景确定，若忘掉这个空白因子，就得不到归一化的计数律。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

令 $Y=e^{-M}\in(0,1]$。它不退化，且 $b>1$ 时 $y^b$ 严格凸，故 $E Y^b>(E Y)^b$。因有正概率 $M>0$，$Y^b\le Y$ 且有正概率严格小，得 $q(D)^b<q^{!}(D)<q(D)$。范例中 $M=\rho |D|e^{U-v/2}$、$b=e^v$ 且 $v,|D|>0$。随机空窗概率不能直接改写成平均概率的固定方幂。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

设 $E_!$ 为 Palm 加权后的期望，权重与 $L$ 成正比。完整窗内只有一个点的条件律再乘 $w(L)=e^{-VL}$，故其均值为 $E_![Lw(L)]/E_![w(L)]$，和 $E_!L$ 的差是 $\operatorname{Cov}_!(L,w(L))/E_![w(L)]$。取独立的 $L,L'$，分子可写为 $\tfrac12 E_![(L-L')(w(L)-w(L'))]$。$w$ 严格下降、$L$ 不退化，故该协方差严格为负；分母为正。于是明确观察到其余位置为空，对强度的判断严格低于单点 Palm。所有期望存在，因为加权 lognormal 有有限一阶矩且 $w\le1$。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

同分布各处的曝光倾斜后，区域合并点的平均值为 $\mu+\beta v=1+(1/2)2=2$，而区域平均的先验期望仍为一。噪声方差换成三仍为零均值的独立标记误差，增加的是波动，不改变合并读数均值的极限。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

面积各占一半，所以面积均值 $(0+2)/2=1$。强度分别为 $1$ 与 $e^{2\log2}=4$。独立重复时，合并样点来自第二块的比例趋于 $4/(1+4)=4/5$，故平均为 $(4/5)\cdot2=8/5$。这个算式只用 Poisson 面积强度，不要求这道确定场例子本身来自高斯分布。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

点数 $N\sim\operatorname{Pois}(4)$，每点贡献 $3/2$，再除窗面积二，得 $\widehat M_0=3N/4$。其条件均值为三，方差为 $(3/4)^2\cdot4=9/4$。若一条记录都没有，估计是零，条件无偏说的是重复随机点图的平均，不是每张图上都填三。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

坐标强度为 $e^2$。用指数倾斜，$\mathbb E[Y e^{-Y}]=e^{-2+1/2}(2-1)$，故错误的单位体积贡献期望为 $e^{1/2}$。正确贡献为 $e^{-Y-1/2}(Y+1)$，其期望乘 $e^2$ 后恰为 $2$。校正既包括指数常数，也包括读数里的加一，少做任一项都不能复原这次均值。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

代 (23.5)，积分的被积常数为 $(0-1)^2+1=2$，指数系数 $e^{\beta^2\tau^2}=e$，面积因子为一，故方差为 $2e$。无标记噪声时，每次采到的真场都为零，整个无偏估计恒为零，条件方差也是零。无偏修正并不保证低方差。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

方程是 $z+e^z=0$，在 $-1$ 的值为 $-1+e^{-1}<0$、在 $0$ 的值为 $1>0$，且导数 $1+e^z>0$，所以唯一根在 $(-1,0)$。若忽略已观察到的零点数，只剩标准正态先验，众数为零。全空与从未观察的意义不同。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$\beta=0$ 时计数不含 $z$，后验来自 $z^2/2+(1-z)^2/2+(3-z)^2/2$。整平方后准确的正态均值为 $(1+3)/3=4/3$，方差 $1/3$。改变曝光只改变 $z$ 无关的计数项，不改此处给定参数时的后验；若还要估 $a$，那份次数信息当然不能扔掉。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

原点的梯度为 $(-2,1)^{\mathsf T}$，Hessian 为 $\begin{pmatrix}4&-1\\-1&3\end{pmatrix}$，因为第一格还有一个读数的曲率，第二格只加 Poisson 曲率。Newton 步从零走到 $-\frac1{11}\begin{pmatrix}3&1\\1&4\end{pmatrix}(-2,1)^{\mathsf T}=(5,-2)^{\mathsf T}/11$。$Q$ 的最小本征值为一，原点的平方梯度范数为五，所以 (24.3) 给原点代价差至多 $5/2$；这个界并不声称单一步就已经在众数。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

分母的加权后验均值为 $2(3/2)+1(2)=5$；新基线是 $\log(5/5)=0$。若给出的后验确是在 $a_{\rm old}=\log2$ 处算得，则旧分数为 $5-2\cdot5=-5$。后验平均要按旧值提供，不能拿已经切到新值的不同后验当固定分母。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

全空使分数为 $-e^a\sum_i c_i\mathbb E_a[e^{\beta Z_i}\mid\text{全空}]<0$，因此降低 $a$ 会一直提高似然；当 $a\to-\infty$，空图概率趋于一，无有限最优值。另一方面，固定 $a$ 后，关于 $z$ 的 Hessian 仍至少为 $Q\succ0$，并有先验二次项保证目标趋于无穷，故存在唯一众数。前者优化的是未知基线的边际似然，后者条件于已给基线优化场值，并不矛盾。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

原来是 AR(1) 型相关，可由方差一的平稳递推 $X_{i+1}=(4/5)X_i+(3/5)Z_{i+1}$ 产生，其中 $Z$ 独立标准正态。硬删后相邻两项都是 $4/5$，不相邻项为零，行列式 $1-2(4/5)^2=-7/25<0$，不是正半定矩阵。三角渐消在距离一的乘子为 $1/3$，距离二为零，故行列式 $1-2(4/15)^2=193/225>0$，且首两阶顺序主子式也为正。合法性亦可直接由 Gram 性保证。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

原权重 $w=3/5$，原最优风险 $1-(3/5)^2=16/25$。渐消权重是 $u=3/10$，真实超额风险是 $(3/10-3/5)^2=9/100$，故真实风险 $73/100$。在渐消模型里交叉协方差只有 $3/10$，它算得的条件方差是 $1-(3/10)^2=91/100$，不是采用同一权重在原模型中的误差。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

只保留整数间隔 $|i-j|<nR$；至多 $n(1+2\lfloor nR\rfloor)$ 个条目。至少中间一半的站点到网格端点距离近似 $1/4$ 以上，在固定 $R<1/4$ 时它们左右各有至少 $\lfloor nR/2\rfloor$ 个支持内邻站，因此有常数乘 $n^2$ 的下界。若 $R_n=4/n$，仅间隔 $0,1,2,3$ 保留。$n\ge4$ 时总数为 $n+2[(n-1)+(n-2)+(n-3)]=7n-12$，为线性。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$K=2I_2$、$k=(1/2,1/2)^\top$，所以 $w=(1/3,1/3)^\top$、$u=(1/4,1/4)^\top$。原矩阵沿两坐标相加方向的特征值为 $3$，所以超额风险 $3\cdot2(1/12)^2=1/24$。白化矩阵 $M$ 的特征值为 $2/3,2$，故 $\gamma=2/3$ 而 $\epsilon=1$，简便判据不成立。右端位移 $(k-c)-(K-C)w=(-1/6,-1/6)^\top$，白化后平方范数是 $1/54$，乘 $\gamma^{-2}=9/4$ 为 $1/24$，这个例子恰好等于真值。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

$c-k=(1/2,1/2)^\top$，$(K-C)b=(-1/5,-1/4)^\top$，$k-Kb=(0,1/10)^\top$。三项和是 $e=(3/10,7/20)^\top$，也等于直接算的 $c-Cb$。由 $C^{-1}=\tfrac13\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$，超额风险 $e^\top C^{-1}e=43/600$，超过准确渐消解的 $1/24=25/600$。模型项与计算项是向量贡献，二者平方一般不能简单相加。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

令 $M=\begin{pmatrix}1&t\rho\\t\rho&1\end{pmatrix}$，则 $K=sM$。两个准则的均值中，依赖 $s$ 的部分形如 $-\log s-A/(2s)$，其中单渐消的 $A$ 是 $r^{-1}\sum_iY^{(i)\top}M^{-1}Y^{(i)}$，双渐消的 $A$ 则用 $M^{-1}\circ T$。因 $A>0$ 几乎处处，唯一最大点是 $A/2$。取迹得到单渐消的期望比例 $(1-t\rho^2)/(1-t^2\rho^2)=82/91$，双渐消则为 $\operatorname{tr}(M^{-1}M)/2=1$。所以同一批读数在单渐消下拟合到平均偏低的尺度。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

$K=sI_2$，不依赖 $\rho$，所以不存在从该准则辨认 $\rho$ 的唯一最大点。对 $\vartheta=\log s$，$K_\vartheta=K$，故 $H=\operatorname{tr}(I_2)/2=1$；分数为 $(Y_1^2+Y_2^2)/(2s)-1$。两个标准化平方的方差各为 $2$，协方差为 $2\rho^2$，所以 $J=1+\rho^2$。每 $r$ 次独立复测的首阶方差是 $(1+\rho^2)/r$，高于直接用曲率所得的 $1/r$。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

真值处 $K=C_0=I_2$，$K_\rho=t\begin{pmatrix}0&1\\1&0\end{pmatrix}$。再渐消一次得到 $Q_\rho=t^2\begin{pmatrix}0&1\\1&0\end{pmatrix}$，而迹中心项为零。因此 $U=t^2Y_1Y_2$，$H=t^2$，$J=t^4$。夹心方差是 $H^{-2}J=1$，所以标准化 $\sqrt r(\widehat\rho-\rho_0)$ 的渐近方差不变；分数波动与曲率一起按 $t^2$ 缩小。$t=0$ 时两者都为零，参数不可辨识，不是同一极限公式的有效取值。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

$K^{-1}\circ T=(1-t^2\rho^2)^{-1}\begin{pmatrix}1&-t^2\rho\\-t^2\rho&1\end{pmatrix}$。它的行列式是 $(1-t^4\rho^2)/(1-t^2\rho^2)^2$，而 $\det K=1-t^2\rho^2$。对高斯二次型积分，所求为 $[\det K\det(K^{-1}\circ T)]^{-1/2}=\sqrt{(1-t^2\rho^2)/(1-t^4\rho^2)}$。它随候选 $\rho$ 变化，不是只差与参数无关的归一化常数。因此不能把这个准则当成通常的观测似然。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

按群排序，$K_\theta$ 与 $YY^\top\circ T$ 都是两块对角。对数行列式等于两块之和，迹也是两块之和，所以准则是两个群内准则相加，完全不含跨组协方差信息。若两组各只有一个站，在真值为单位方差处，分别用各自的对数方差当参数，两分数为 $(Y_1^2-1)/2$ 与 $(Y_2^2-1)/2$。若真实读数的相关为 $\rho\ne0$，它们的协方差为 $\rho^2/2>0$。矩阵的零块只出现在拟合准则，不会替读数制造独立性。

</div>


## 第二十七章

[返回本章](27_matrix_normal_flip_flop_and_geodesic_uniqueness.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$\det A=16$，故 $A$ 除以四得到 $\operatorname{diag}(1/2,2)$，同时 $B$ 乘四得 $\operatorname{diag}(12,20)$。原联合行列式为 $16^2\cdot15^2=57600$；新因子行列式分别为一和 $240$，联合行列式 $240^2=57600$，乘积矩阵本身也完全相同。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

因为 $Y$ 的第 $i,j$ 列之间的协方差块是 $(B_0)_{ij}A_0$，有 $\mathbb E[YB^{-1}Y^\top]=\operatorname{tr}(B^{-1}B_0)A_0$。第一步给 $A=cA_0$，$c=\operatorname{tr}(B^{-1}B_0)/q>0$。再按同行块的同样计算，$B^+(A)=\operatorname{tr}(A^{-1}A_0)B_0/p=B_0/c$。联合乘积为真值。有限样本的两个散布没有这份精确因子关系，所以通常不止一轮。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

若乘积等于 $S$，任一对角块是 $B_{jj}A$，且 $B_{jj}>0$，所以 $A$ 必须对角。由于 $A$ 可逆，所有非对角块为零迫使 $B$ 也对角。乘积的四个对角元应排成一个秩一的 $2\times2$ 表；这里两个列块分别为 $(1,2)$ 与 $(3,5)$，行列式 $1\cdot5-2\cdot3=-1$。因此不存在所设分解。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

沿因子曲线 $\det A(t)=\det A_0[\det(A_0^{-1/2}A_1A_0^{-1/2})]^t=(\det A_0)^{1-t}(\det A_1)^t=1$。这里只使用了行列式乘法、正定矩阵幂的谱意义。矩阵本身不需要可交换；先做夹心共轭再取幂，正是避免将非交换因子直接并作 $A_0^{1-t}A_1^t$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

整体改成 $u\widehat C$ 后，目标的变化部分为 $d\log u+u^{-1}\operatorname{tr}(S\widehat C^{-1})$。在 $u=1$ 导数为零，故迹等于 $d=pq$。固定 $\det A=1$ 不会禁止这条路径，只要用 $u\widehat B$ 替换 $\widehat B$，不动 $\widehat A$ 即可。

</div>

## 第二十八章

[返回本章](28_gaussian_covariance_separability_likelihood_test.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$d=6$，全空间维数 $6\cdot7/2=21$；因子维数分别为三和六，但相反尺度变化抵消，故可分维数为 $3+6-1=8$。相减得到自由度十三。若直接加三和六，会把不改联合协方差的一维变化错误计入。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

两偏迹是 $\operatorname{diag}(4,7)$ 与 $\operatorname{diag}(3,8)$，减去的标量是 $11/4$。投影对角元为 $(3,9,13,19)/4$，残差为 $(1,-1,-1,1)/4$，范数平方 $1/4$。局部替代的非中心参数取一半，即 $1/8$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$(J\otimes J)^\top=(-J)\otimes(-J)=J\otimes J$，而两边任一偏迹都乘了 $\operatorname{tr}(J)=0$，因此是对称且正交于 $\mathcal T$。其 Frobenius 范数平方为 $\|J\|_F^4=4$。方向乘 $a$，平方范数乘 $a^2$，非中心参数为 $2a^2$。只考虑两个对称迹零矩阵的张量积，会漏掉这一类方向。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

记 $H=I_q\otimes U+V\otimes I_p$。第一个是 $\exp(V/\sqrt N)\otimes\exp(U/\sqrt N)$，必可分。第二个只在 $N$ 大时保证正定，不保证可分；如 $U,V$ 都为 $\operatorname{diag}(1,-1)$，它的对角元 $(1+2/\sqrt N,1,1,1-2/\sqrt N)$ 排成的因子表行列式为 $-4/N$。但两者 $\sqrt N(C_N-I_d)$ 都趋于 $H\in\mathcal T$，残差局部移位为零，故检验都趋于同一个中心卡方。二阶偏离在这一局部尺度上看不见。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

对任意正定 $C$，公共均值的极大似然估计都是 $\bar z$，从平方和分解可知换其它均值会额外增加 $N(\bar z-\mu)^\top C^{-1}(\bar z-\mu)$。于是两模型仍可共享同一个散布，换成 $S_{\rm cent}=N^{-1}\sum_i(z_i-\bar z)(z_i-\bar z)^\top$ 即可；$N>d$ 时这个中心化高斯散布几乎处处正定。在真实均值中心化的坐标下，$S_{\rm cent}-S=-\bar z\bar z^\top=O_p(N^{-1})$，故乘 $\sqrt N$ 后消失，局部高斯矩阵与两个协方差空间都没变，自由度不变。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

取位置零、一，只使用第一种读数，所声称协方差为 $\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)$，特征值为三和负一，因而不是半正定矩阵。等价地，两个位置读数之差的方差应为 $1+1-2\cdot2=-2$，不可能成立。每个滞后处的矩阵正定并不能保证跨位置的整个方差结构合法。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

两个系数矩阵都是秩一半正定矩阵，故可由定理 29.2 构造合法模型。由于 $c_1(0)=c_2(0)=1$，同位置协方差为 $B_1+B_2=2I_2$；两个读数同站点不相关。任意滞后处的交叉协方差为 $c_1(h)-c_2(h)$，在两标量函数值不同的滞后上却一般非零。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

独立潜场 $U,V$ 的点方差均为一，所以 $Z_1$ 方差为二、$Z_2$ 方差为五。同站点协方差 $1-2=-1$，相关系数为 $-1/\sqrt{10}$。交叉协方差 $e^{-|h|}-2e^{-2|h|}=e^{-2|h|}(e^{|h|}-2)$，在 $|h|=\log2$ 时为零，距离较小时负，较大时正。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

当 $c_1=c_2=c$ 时，两项的总贡献为 $(B_1+B_2)c$，且 $c(0)=1$。若其它成分已固定，则这两个成分的矩阵和可由同位置协方差减去其它项得到，但分拆并不唯一。例如对任意固定非零半正定矩阵 $B$，选 $B_1=t B,B_2=(1-t)B$，$0<t<1$，均得到相同的矩阵和及相同的完整协方差。潜场高斯时，整个观察分布也相同。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

由标量偶协方差，$K_{12}(-h)=c(-h+a)=c(h-a)=K_{21}(h)$，对另一交叉项同理，对角项本身为偶函数。所以合法的滞后转置关系成立。取 $h=a\ne0$，$K_{12}(a)=c(2a)$、$K_{21}(a)=c(0)$；对 $c(h)=e^{-|h|}$ 二者不同。因此 $K(a)$ 不对称，而实偶标量协方差和对称矩阵的有限乘积和在每个滞后处都对称，故不能给出上述反例。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

单站点的 $C=(1)$、$k=(1/2)$。由高斯条件公式，预测均值为 $\frac12 Z_1(x_1)$，预测方差为 $4[1-(1/2)^2]=3$。在可分、完整、无噪同站条件下，定理 30.1 给加上所有其它读数后均值和方差保持不变。不能把同站额外读数当成新的独立第一类观测来重复降低方差。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

设 $z=x_i$，则 $k_z$ 为 $C$ 的第 $i$ 列，故 $C^{-1}k_z=e_i$，于是 $k^\top C^{-1}k_z=k_i=c(x_0-z)$。所以剩余交叉协方差 $B_{12}(c_{0z}-k^\top C^{-1}k_z)$ 为零。若剩余方差正，（30.3）给出零增益；若剩余方差为零，新增读数本来已完全确定，同样不增加信息。两种结论都不需要限制 $B_{12}$ 的具体大小，只需它满足模型正定性。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

仅用第一类读数时方差是 $1-(1/2)^2/(1+1)=7/8$。将给定数值代入（30.4），得增益为 $(1/4)(1/4)/[2(2-1/4)]=1/56$，故加入第二类读数后的方差为 $7/8-1/56=6/7$。原站点含噪，使原本同站抵消的交叉信息重新产生作用。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

目标和原观测方差均为二，交叉协方差是 $c_1+c_2=1$，所以只用第一类读数时方差为 $2-1^2/2=3/2$。第二类读数与第一类站点读数独立，和目标的协方差却是 $c_1-c_2=1/2$；由（30.5）方差再减少 $(1/2)^2/2=1/8$，得到 $11/8$。两者方差差额恰为 $1/8$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

令 $t=\tau^2$，则（30.4）中分子分母的最高次数都是 $t^2$，所以 $\lim_{t\to\infty}G_{\rm noise}=r^2\rho^2$。同时第一类含噪读数单独提供的方差降低量 $\rho^2/(1+t)$ 趋零。因此在此极限下，仅有第二类无噪声读数的目标交叉协方差 $r\rho$ 和观测方差一，给出相同的降低量 $(r\rho)^2/1$，正好与（30.4）的极限吻合。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

三个方向的距离平方分别为 $1,4,7$，由（31.2）得 $A_{12}=(7-1-4)/2=1$，所以 $A=\left(\begin{smallmatrix}1&1\\1&4\end{smallmatrix}\right)$。首主子式为一、行列式为三，故对称矩阵正定。差方向的距离平方为 $1+4-2=3$，因此 $C(e_1-e_2)=e^{-3}$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

相关等值椭圆写成 $h_1^2/9+h_2^2=r^2$。横轴半长 $3r$，纵轴半长 $r$，比例为三。相同长度 $t>0$ 的横向和纵向位移，变换半径分别为 $t/3,t$。严格递减的径向函数在前者处数值更大，因此横向相关衰减较慢。这一结论不需要知道曲线的具体衰减速率。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$\det A_1=16$，其二维尺度归一化因子为四。取 $A_2=A_1/4=\operatorname{diag}(1/2,2)$，行列式为一。对于同一位移，新半径是原半径的一半，故应取 $\phi_2(r)=\phi_1(2r)=e^{-4r^2}$。于是 $\phi_2(\sqrt{h^\top A_2h})=e^{-4h^\top A_2h}=e^{-h^\top A_1h}$，确实给出相同协方差。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

设 $B=c^2A$。由（31.3），$g(u)^2=u^\top B u$，故 $B_{11}=4,B_{22}=9$，且 $(4+9+2B_{12})/2=15/2$，从而 $B_{12}=1$。所以 $B=\left(\begin{smallmatrix}4&1\\1&9\end{smallmatrix}\right)$，首主子式为四、行列式为三十五，正定。以上数据确定的是 $c^2A$，并未分别决定 $c$ 与 $A$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

非零滞后的观测半变异函数 $\gamma_{\rm obs}(ru)=\tau^2+a(u)r^2+o(r^2)$，所以 $\gamma_{\rm obs}(2ru)/\gamma_{\rm obs}(ru)\to1$。扣除非零滞后处共同的噪声项 $\tau^2$ 后，分子为 $4a(u)r^2+o(r^2)$，分母为 $a(u)r^2+o(r^2)$，比值趋四。直接对未扣噪数据套用幂次估计会把块金截距错误解释成连续场的短距离变化。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

由（32.1），$K_{11}=2(1-1/2)=1,K_{22}=2(1-1/4)=3/2$，而 $K_{12}=1/8-1/2-1/4+1=3/8$，故

$$
 K=\begin{pmatrix}1&3/8\\3/8&3/2\end{pmatrix}.
$$

代入（32.2），两估计量的方差分别为 $1/(2N),9/(8N)$，协方差为 $9/(128N)$。它们跨场独立平均，但同一场中的方向误差不独立。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

$K_{ii}=2\gamma_i=3/2$，故 $V_{ii}=K_{ii}^2/2=9/8$。变换导数 $(\sigma^2-\gamma_i)^{-1}=4$，由（32.3）得到渐近方差 $4^2(9/8)=18$。因此所求中心化乘 $\sqrt N$ 的极限分布为 $N(0,18)$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

两方向距离平方只是 $a_1=A_{11},a_2=A_{22}$，不含非对角元素。因此任取 $|b|<1$，矩阵 $\left(\begin{smallmatrix}1&b\\b&1\end{smallmatrix}\right)$ 均正定且在两方向给出同一半变异函数 $\sigma^2(1-e^{-1})$。例如 $b=0$ 和 $b=1/2$。增加重复次数只改善这两个边缘量的精度，不会在这两个方程中加入新的未知量信息；若还利用同一地图两个增量的联合协方差，则（32.1）中可出现差方向，属于另外的信息来源。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

约束差为 $v^\top\widehat{\mathbf a}=-2-4+4+2.3=0.3$。因此

$$
 J_N=\frac{100(0.3)^2}{4}=2.25 .
$$

根据给定的渐近临界值 $3.84$，本次不拒绝模型，但这不证明模型严格为真；统计量也可能因为样本误差或检验功效不足而较小。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

新增滞后若与旧滞后完全相同，在每份地图上两个增量、其平方以及平均估计量都逐项相等。于是 $K$ 的对应行列重复，且 $V=(K_{ij}^2/2)_{ij}$ 的相同行列重复；两条方向的真半变异函数相同，因此 $T$ 的对应对角项也相同，$\Omega=TVT$ 仍有重复行列。差向量（对应两个位置取一、负一，其余为零）属于 $\Omega$ 的核，并湮灭设计矩阵 $H$。新增的一行只重写原约束，既没有独立观测误差，也没有独立的二次型限制。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

最近邻的条件系数均为 $1/2$，首创新方差为一，后两个为 $1-(1/2)^2=3/4$。因此

$$
 L=\begin{pmatrix}1&0&0\\-1/2&1&0\\0&-1/2&1\end{pmatrix},
 \qquad D=\operatorname{diag}(1,3/4,3/4).
$$

按创新生成 $Y_1=\eta_1,Y_2=Y_1/2+\eta_2,Y_3=Y_2/2+\eta_3$，各创新独立。逐项计算得三者方差均为一，相邻协方差均为 $1/2$，非相邻为 $1/4$，恰与给定协方差一致。高斯向量的均值和协方差唯一决定其分布，所以近似精确。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

近似非相邻协方差为 $ab=1/6$。原协方差行列式为 $1-a^2-b^2=23/36$，近似行列式为 $(1-a^2)(1-b^2)=(8/9)(3/4)=2/3$。由例题 33.6，前向 KL 为

$$
 \frac12\log\frac{2/3}{23/36}=\frac12\log\frac{24}{23}.
$$

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

独立模型对应两个空父集。最优边缘分别为真实的标准正态，实际联合行列式为 $1-r^2$，近似行列式为一，故 KL 为 $-\frac12\log(1-r^2)$。若分别以任意密度 $g_1,g_2$ 代替真实边缘，依据（33.4），总 KL 还要增加 $D_{\rm KL}(N(0,1)\|G_1)+D_{\rm KL}(N(0,1)\|G_2)$，非负且只有两个边缘真实一致时为零。因此任意其他高斯边缘都不能改进。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

空邻域给 $v_{iN_i}=\Sigma_{ii}$。完整前序分解产生条件方差乘积 $\prod_i v_{iF_i}=\det\Sigma$，因为逐步取 Schur 补等价于单位下三角行列式分解。代入（33.5）得所需公式。KL 为零恰实际联合分布与独立真实边缘的乘积分布相同；对于高斯，等价于所有非对角协方差为零。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由（33.3），$(\widetilde\Sigma^{-1})_{12}=\sum_iL_{i1}L_{i2}/d_i$。只有第三行同时含这两列的非零元素，贡献 $(-\alpha)(-\beta)/d_3=\alpha\beta/d_3$。因此若两个系数非零，精度中出现两父节点之间的非零项，即使下三角因子中它们之间没有直接的父关系。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

由（34.4），平均 KL 为 $\frac12\log(3/2)$；由（34.3），两个条件均值的均方差为 $3-2=1$。后者精确表明完全观测线性预测相对于邻域预测所减少的均方误差。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

条件相关系数为 $3/\sqrt{4\cdot9}=1/2$。由（34.5），新条件方差为 $4-3^2/9=3$。由（34.6），KL 收益为 $-\frac12\log(1-(1/2)^2)=\frac12\log(4/3)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$Y=B+E$ 与 $X_2=A+2B$ 的协方差为二、后者方差五，故 $v_{\{2\}}=2-4/5=6/5$。加入 $X_1=A$ 后，$B=(X_2-X_1)/2$ 已确定，目标只剩 $E$ 的方差一。因此加入 $X_1$ 的收益为 $6/5-1=1/5$，仍大于从空集单独加入 $X_1$ 的零收益。改动系数并未消除信息互补，边际收益递减仍失败。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$\Gamma=(1/2)I+(1/2)\mathbf1\mathbf1^\top$，在常数方向的特征值为二，在正交补的两个特征值各为 $1/2$，故行列式为 $1/2$。式（34.7）给平均 KL 为 $\frac12\log2$。真实目标和的方差是 $\mathbf1^\top\Gamma\mathbf1=6$，独立预测将协方差交叉项置零，给方差三。均正确的三个边缘不确定性低估了目标总和的联合波动。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

联合近似为 $q_X(x)p(y_1|x)p(y_2|x,y_1)$。后两个因子逐步积分都是一，故其观测边缘就是 $q_X(x)$。给定 $X=x$，该边缘约去，剩余 $p(y_1|x)p(y_2|x,y_1)=p(y_1,y_2|x)$，完全正确。若 $q_X\ne p_X$（在非零测度集合上），联合近似仍不同于实际联合分布，而且其联合 KL 恰等于 $D_{\rm KL}(P_X\|Q_X)>0$，也可能无穷大。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$B=(1,1/2)^\top$，故 $Q=\left(\begin{smallmatrix}2&1\\1&1/2\end{smallmatrix}\right)$，$R=\operatorname{diag}(0,5/2)$。给定第一个坐标后，第二点的条件均值是第一点的一半，条件方差 $5/2$ 不随观测值改变。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

真实后验均值为 $(4/5)3=12/5$，方差 $4/5$；低秩模型没有保留任何第二点的随机性，后验均值和方差均为零。若这个零预测放在真模型的所有可能场和读数上求均方误差，它不使用观测、也没有偏置，误差就是第二点自身的均方 $4$，不是低秩模型报告的零。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

剩余主块为 $\left(\begin{smallmatrix}1&1/2\\1/2&1\end{smallmatrix}\right)$，两个单位方向为其特征向量，方差分别 $3/2,1/2$。只补对角线后的剩余主块为单位矩阵，两方向方差都等于 1；它低估了同向成分、高估了差向成分，虽两个坐标各自的边际方差保持正确。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

由 $V_S=0$ 和观测仅测 $S$ 上的组合，$Y=HBU+\varepsilon$，所以 $Y$ 与 $V$ 独立。真模型的 $F\mid Y$ 等于 $BU\mid Y$ 加一个独立的原剩余场。低秩模型对诱导值使用同一先验与同一观测方程，只是令 $V=0$；两者后验均值相等，真条件协方差等于低秩条件协方差加 $R$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

第一点的方差 2 最大，但它独立，所以保留它只减少自己的剩余方差 2。选第二点，减少量为
$$
 \frac{(3/2)^2+(7/5)^2}{3/2}=\frac{421}{150}>2 .
$$
这是因为它还解释了第三点的一部分波动。矩阵是正定的：两点相关块的特征值为 $3/2\pm7/5$，均为正。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

$HV=0$ 几乎处处，因此 $E=0$。观测似然只依赖 $U$，真后验等于低秩高斯后验 $q_U^*$ 与独立先验 $p_V$ 的乘积，已经属于近似族。由（36.4）和真密度 $N(y;0,A+E)$，差值为零，也可由（36.3）看成两份后验相同使 KL 为零。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$D=1,A=1,E=4$。在 $y=0$ 时（36.5）的最后一项为零，差是 $2-\tfrac12\log5$。真数据方差为 5，二次项的期望为 $\tfrac12(1-1/5)\cdot 5=2$，因此平均差为 $4-\tfrac12\log5$。单次读数恰为零和在真分布上平均二次项不是同一件事。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

观测剩余迹为 $1+2=3$；$\operatorname{tr}(A^{-1}E)=1/2+2/3=7/6$；行列式为 $(1+1/2)(1+2/3)=5/2$。所以平均差为
$$
 \frac32+\frac12\left(\frac76-\log\frac52\right)
 =\frac{25}{12}-\frac12\log\frac52.
$$
它约为 $1.625$，在下界 $3/2$ 与上界 3 之间。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$H=(0,0,1)$。当前 $R$ 第二列与第三位置不相连，$HR_{:,2}=0$，故选择第二点不降低观测迹。第三列给 $HR_{:,3}=1$，且 $R_{33}=1$，所以保留第三点使观察迹减少 1，降到零。按最大剩余方差会挑第二点，按所观测方向的剩余误差则挑第三点。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

保留第一个时，未保留的第二方向方差为 1，它的迹为 1，且观测值是 10。由（36.5），差为 $\tfrac12[1-\log2+100(1-1/2)]=(51-\log2)/2$。保留第二个时，未保留的第一方向方差为 4，迹为 4，且观察值是零；差为 $(4-\log5)/2$。第一个选择迹更小，但因没有预见第二方向的大读数，该次下界反而远不如第二个选择紧。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

这是一棵树，两段有向边差相互独立，方差分别为 $1/(3\cdot2)=1/6$ 和 $1/(3\cdot4)=1/12$。两端之差等于两段差的和（方向反转不影响方差），合计 $1/4$。无论固定哪个点，两端差不受添加共同常数的影响，答案不变。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

取独立的单位方差边差 $d_1,d_2$。固定第一点时读数为 $(0,d_1,d_1+d_2)$，方差依次为 $0,1,2$。三点和为零时从每项减去 $(2d_1+d_2)/3$，得到 $(-(2d_1+d_2)/3,(d_1-d_2)/3,(d_1+2d_2)/3)$，方差为 $5/9,2/9,5/9$。两端差在两种模型中都是 $d_1+d_2$，方差都是二。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

向量 $(1,1,-1,-1)$ 的坐标总和为零，却在两个分量上分别取常数，所以是一个仍未消掉的零方向。沿它的直线无衰减，无法归一化。可以改用 $x_1+x_2=0$、$x_3+x_4=0$ 两个独立条件，也可各固定一个点，例如 $x_1=x_3=0$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

零空间为全一向量的张成，$e_i$ 在其中的正交投影是 $\mathbf1/n$，平方长度为 $1/n$。故绝对读数方差的发散首项为 $1/(\tau\kappa n)$，剩余部分有有限极限。两点之差的系数向量 $e_i-e_j$ 与 $\mathbf1$ 正交，故没有这一项。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

该图 $L=3I-\mathbf1\mathbf1^{\mathsf T}$，在和为零子空间等于 $3I$，故 $h=(1/3,-1/3,0)$，对比方差 $h_1-h_2=2/3$。若仅保留边 $1$–$2$，第三点是孤立分量，但同一条边上的差依然是可定义对比，方差为一。新增的两条边提供了另一条通过第三点的路径，使相同的对比松动得更少。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

连通图的零空间为常数向量。差值观测的行向量满足 $H\mathbf1=1-1=0$，整体常数平移仍未锚定，不能全空间归一化。绝对读数的行向量满足 $H\mathbf1=1$，共同核为零，后验可以归一化。无论噪声大小，只要协方差有限且正定，判据是同一个。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

取 $K$ 的列为 $(1,1,0,0)^{\mathsf T}$ 和 $(0,0,1,1)^{\mathsf T}$。两条差值观测都给一行 $(1,-1)$，所以 $HK$ 秩一。它可以约束两块的相对水平，剩余零方向为 $(1,1,1,1)$。再加一条带噪绝对观测 $x_1$，其在 $HK$ 的新行为 $(1,0)$，矩阵达到列满秩；也可加 $x_1+x_3$，它对应新行 $(1,1)$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

差值 $d=x_2-x_1$ 的内禀分布是 $N(0,1/\tau)$，观测 $Y=d+\epsilon$ 只给它加精度 $1/r$。配方得到 $d\mid y\sim N(y/(1+\tau r),\,r/(1+\tau r))$。同时移动两点不改变先验因子和似然，该共同方向仍不能归一化；只有对比的后验是正规概率分布。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$Q_*=\begin{pmatrix}2&-1\\-1&1\end{pmatrix}$，逆为 $\begin{pmatrix}1&1\\1&2\end{pmatrix}$，且 $b=(y,0)^{\mathsf T}$，故后验均值 $(y,y)^{\mathsf T}$。差的均值为零，方差为 $1+2-2\cdot1=1$。提前固定两点之和为零则依例题得到均值 $-2y/5$、方差 $4/5$，原因是那个约束令绝对读数额外携带了差值信息。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$b$ 正交于 $\mathcal N_*$，故惩罚后均值在 $u$ 方向之投影为零。$(Q_*+\kappa I)u=\kappa u$，所以逆在单位方向 $u$ 上的方差为 $1/\kappa$。这个方向的概率分布完全由外加的正则惩罚决定；当惩罚趋零，方差发散，而不是靠已有观测变成确定。

</div>


## 第三十九章　高斯总信息的边际递减

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

两观测的协方差是 $\begin{pmatrix}2&1\\1&2\end{pmatrix}$，行列式为 3；纯噪声矩阵为单位阵，行列式为 1。因此总信息是 $\tfrac12\log3$。单步为 $\tfrac12\log2$ 和 $\tfrac12\log(3/2)$，加起来相同。矩阵的非对角元 1 来自两次都在测同一个潜信号，不代表仪器噪声相关。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

单点增量按信号噪声比排序。第一个比值 $2/8=1/4$，第二个 $1/1=1$，应选第二个。只按先验信号方差会错误地选第一个，因为它漏掉了读数噪声更大的代价。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$J=\tfrac12\log(1+v/\tau^2)$ 随 $\tau^2\downarrow0$ 趋于无穷，而不是有限的“无噪行列式”。公式里的 $\tau^{-1}$ 与条件于信号的读数熵都依赖严格正的噪声方差；精确连续读数无需为其设计一个有限噪声基准。若要衡量它对指定目标方差的作用，可以改用下一章的量。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

每一步至少填当前最优差额的一半。最初 $J(G_0)=0$，故第一步至少达到最优总信息的 $1/2$；剩下的差额至多 $1/2$，再减半后至多 $1/4$，因此两步后至少达到 $3/4$。第一步比较的仍是两点最优预算，不应换成一点最优后误读这个分数。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

观测方差为 $2,3$，交叉协方差为 $1-1=0$，所以观测协方差行列式为 6。纯噪声的协方差为 $\begin{pmatrix}1&-1\\-1&2\end{pmatrix}$，行列式为 1。于是 $I(U;Y_1)=\tfrac12\log2$，$I(U;Y_2)=\tfrac12\log(3/2)$，联合信息为 $\tfrac12\log6$，大于两个单点之和 $\tfrac12\log3$。故把 $Y_1$ 追加到已有 $Y_2$ 的边际，比最先测 $Y_1$ 更大，违背（39.3）。

</div>

## 第四十章　指定目标的方差下降

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

现在 $\operatorname{Var}(Y_2)=4$，单测它的收益为 $1/4$。给定它后，$\operatorname{Cov}(U,Y_1\mid Y_2)=-1/4$，且 $\operatorname{Var}(Y_1\mid Y_2)=2-1/4=7/4$。于是加第 1 点再降 $(1/16)/(7/4)=1/28$，总下降为 $1/4+1/28=2/7$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

测 $U$ 时，其后验方差为 $(1/4+1/4)^{-1}=2$，下降 2。测 $V$ 时，其后验方差为 $(1+4)^{-1}=1/5$；因目标中系数为 2，目标方差下降是 $2^2(1-1/5)=16/5>2$。所以只选一个应测 $V$，虽然它自己的先验方差小于 $U$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

贪心选第 3、2 点，新加精度为 $1/8+1/17=25/136$，方差下降为 $25/161$。若选第 1、2 点，第 1 点让 $V$ 的方差降为 $1/257$，第 2 点的等效噪声方差为 $1+16/257$，故目标方差下降为 $1/(2+16/257)=257/530$。两者差距来自后者先测了单独看不贡献目标下降的干扰。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

每条读数增加一个单位精度，方差从 1 降至 $1/2$、再降至 $1/3$。相应两次下降为 $1/2$、$1/6$；相加为 $2/3$，恰等于直接观察两次后的总下降 $1-1/3$。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

对总信息，候选的信号噪声比分别是 1 和 100，故总信息更大的是第二个。对 $U$ 的方差下降则分别为 $1/2$ 和 0，第一个更好。第二个很精确地告诉了我们 $V$ 的情况，却与想估的 $U$ 独立；两个目标不同，次序不必相同。

</div>


## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

按 $k=0,1,2,3$，变换值依次是 $c_0+2c_1+c_2$、$c_0-c_2$、$c_0-2c_1+c_2$、$c_0-c_2$。实对称循环矩阵半正定当且仅当这三种不同的数值都非负；相应的频率可以取零值而不违反半正定。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

由 $(c_0,c_1,c_2)=(1,1/2,1/4)$，直接得到 $(9/4,3/4,1/4,3/4)$。闭式分子在偶数 $k$ 时为 $(3/4)(3/4)$、奇数时为 $(3/4)(5/4)$；分母在 $k=0,1,2,3$ 处分别为 $1/4,5/4,9/4,5/4$。逐个约简给出同一组数。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

前四点的绝对位置差只有 $0,1,2,3$，均不超过 $m=3$，镜像把正负同一差值赋予相同的 $c_j$。纳入第五点会产生差值 4；在长度 6 的圆环上这会被识别为差值 $-2$，因此把本应是 $c_4$ 的协方差写成 $c_2$。除非这两个值恰相同，否则不再保留目标矩阵。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

零频率的特征值为 $M\tau^2$，其余方向为零。协方差平方根为 $(\tau/\sqrt M)\mathbf1\mathbf1^\top$，所以所有 $Z_j$ 相等，都等于 $(\tau/\sqrt M)\sum_{i=0}^{M-1}G_i$，一个方差为 $\tau^2$ 的高斯变量。零方向对应目标模型里本来就不存在的差异；添噪声反而会改变协方差。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

命题中的 $Z$ 已经有协方差 $C$，因此 $\sqrt M Z$ 的协方差为 $MC$，每个点方差变成 $Mc_0$。这不是对 FFT 的必要补偿。若用非单位化前向变换，也需看逆变换的配对约定，而不是从前向变换单独推断样本缩放。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

由练习 41.1，按频率顺序是 $1881/625,\ 369/625,\ -119/625,\ 369/625$。目标行列式为 $1-2\rho^2+2\rho^6-\rho^8=(1-\rho^4)(1-\rho^2)^2>0$。虽然两张矩阵共享前三点的主子矩阵，但大矩阵还约束了其他点之间的相关性。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

只有频率 2 的负谱被清除，增量特征值为 $119/625$。在每个位置的对角增量为 $119/2500$；滞后 $j$ 处乘上 $e^{2\pi i\cdot 2j/4}=(-1)^j$。所以滞后 1 改变 $-119/2500$，滞后 2 改变 $119/2500$。两点子矩阵的对角元也各涨同样的量，单纯少保留一个点不能恢复目标边际。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$s(\theta)\ge1-2\sum_{j\ge1}(1/10)2^{-j}=0.8$。尾和为 $(1/10)2^{-m}+2(1/10)\sum_{j>m}2^{-j}=(3/10)2^{-m}$。对任意 $m\ge2$，其值至多 $0.075$，严格小于下界 $0.8$，故命题给正定。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$s(\theta)=2+2\cos\theta$，在 $\theta=\pi$ 处取最小值 0。镜像对每个 $m\ge2$ 没有截尾差，因为 $c_m$ 与更后项都为零，故特征值就是 $s(\theta_k)$，全部非负（$k=m$ 恰为零）。正裕量有利于容纳截尾误差，却不是无误差时半正定的必要条件。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

这里每个 $d_k$ 都在 $[0,\varepsilon]$ 内，所以任意 $i,j$，由三角不等式 $|\Delta_{ij}|\le M^{-1}\sum_kd_k\le\varepsilon$。如果只有 $a$ 个频率为负，上界还可降低到 $a\varepsilon/M$；直接用负谱总质量甚至区分了不同负频率的实际幅度，一般比只看最差幅度更紧。

</div>
