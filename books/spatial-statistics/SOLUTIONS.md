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
