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
