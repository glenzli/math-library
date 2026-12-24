# 第九十章 不精确 FRB 的残差预算与遍历间隙证书

前一章分析了精确近端算子和精确单调映射评价。然而实际近端子问题常用内层迭代求解，算子评价也可能存在数值误差。这里用可验证的次梯度误差定义不精确 FRB，在总误差可和时保留全序列收敛及有限步残差预算，并用一般比较点（不限于精确解）建立遍历间隙证书。

## 90.1 可加误差模型

仍设 $f$ 恰当下半连续凸、$B$ 单调且 $L$-Lipschitz、解集非空，固定 $0<\gamma<1/(2L)$。允许每步输出 $x_{k+1}$ 和 $a_{k+1}\in\partial f(x_{k+1})$，满足

$$
a_{k+1}=-d_{k+1}/\gamma-B(x_k)-u_k+e_k,\qquad
\sum_{k=0}^\infty\|e_k\|=:S<\infty,
$$

其中 $d_k=x_k-x_{k-1},u_k=B(x_k)-B(x_{k-1})$。这里要求的是一个真正的次梯度证书和包含方程残差，而非仅声称近端子问题的目标值误差很小。

假如使用缓存近似值 $\widetilde B_k=B(x_k)+\xi_k$，且近端求解输出满足

$$
a_{k+1}=-d_{k+1}/\gamma-2\widetilde B_k+\widetilde B_{k-1}+\eta_k,
$$

则上述模型中的合并误差正是 $e_k=\eta_k-2\xi_k+\xi_{k-1}$。例如 $\sum_{k\ge0}\|\eta_k\|<\infty$、$\sum_{k\ge-1}\|\xi_k\|<\infty$ 即足以保证误差总预算有限。如此把求解器与评价器误差汇总为同一数学对象。

真实残差仍为

$$
r_{k+1}=a_{k+1}+B(x_{k+1})
=-d_{k+1}/\gamma+u_{k+1}-u_k+e_k.
$$

当只可计算近似映射时，可另外用其已知误差界估计这一真实残差。

## 90.2 扰动势函数与有界性

记 $\theta=\gamma L$、$\delta=1-2\theta>0$，$E_k(z)$ 为前一章的势函数。对任意解 $x_*$，复用单调性和相同代数整理，保留误差项得到

$$
E_{k+1}(x_*)+\delta\|d_{k+1}\|^2
\le E_k(x_*)+2\gamma\langle e_k,x_{k+1}-x_*\rangle .
$$

这一式子的右端含的是新点距离，因此不能在未证明有界性时直接将误差项并入可和级数。

**命题（扰动有界性预算）。** 定义

$$
M=\sqrt{E_0(x_*)}+\frac{2\gamma S}{\sqrt{1-\theta}},\qquad
R=\frac M{\sqrt{1-\theta}} .
$$

则所有 $k\ge0$ 有 $E_k(x_*)\le M^2,\|x_k-x_*\|\le R$，且

$$
\sum_{k=0}^{\infty}\|d_{k+1}\|^2\le Q:=
\frac{E_0(x_*)+2\gamma RS}{\delta}.
$$

**证明。** 令 $h_k=\sqrt{E_k(x_*)}$，由势函数下界 $\|x_{k+1}-x_*\|\le h_{k+1}/\sqrt{1-\theta}$。删除非负距离差分项得

$$
h_{k+1}^2\le h_k^2+2b_kh_{k+1},\qquad
b_k=\gamma\|e_k\|/\sqrt{1-\theta}.
$$

解此二次不等式的非负根，得到 $h_{k+1}\le b_k+\sqrt{h_k^2+b_k^2}\le h_k+2b_k$。求和即得 $h_k\le M$ 和距离预算 $R$。回到原下降式，交叉误差不超过 $2\gamma R\|e_k\|$，将它在 $k$ 上求和并删除末项非负势函数，即得所列 $Q$。

## 90.3 收敛与有限步真实残差

**定理（可和误差下的 FRB 收敛）。** 在上述假设下，所有迭代点收敛到某个精确解，且前 $N$ 步存在一个输出满足

$$
\|r_{k+1}\|^2\le\frac{3[(\gamma^{-1}+L)^2+L^2] Q+3L^2\|d_0\|^2+3S^2}{N}
$$

其中 $0\le k<N$。

**证明。** 由命题，$d_k\to0$，且 $e_k\to0$，于是显式残差 $r_k\to0$。迭代点有界，取收敛子列 $x_{k_j}\to z$。如第89章，$a_{k_j}=r_{k_j}-B(x_{k_j})\to-B(z)$，由次梯度闭图性得 $z\in\mathcal Z$。为证明全序列收敛，将扰动势函数下降式改用这个解 $z$，从 $\|x_{k+1}-z\|\le R+\|x_*-z\|$ 得

$$
E_{k+1}(z)\le E_k(z)+c\|e_k\|,\qquad
c=2\gamma(R+\|x_*-z\|).
$$

于是 $E_k(z)+c\sum_{j=k}^\infty\|e_j\|$ 是非负单调序列。沿所选子列 $d_{k_j},u_{k_j}\to0$，故 $E_{k_j}(z)\to0$，又误差尾和趋零，从而单调序列整体趋零。这说明 $E_k(z)\to0$，再由其下界得 $x_k\to z$。

残差估计来自

$$
\|r_{k+1}\|^2\le3\left[(\gamma^{-1}+L)^2\|d_{k+1}\|^2+
L^2\|d_k\|^2+\|e_k\|^2\right].
$$

对 $0\le k<N$ 求和，两个差分平方和分别至多 $Q,\ Q+\|d_0\|^2$，误差平方和至多 $S^2$。以最小平方残差不超过平均值即得证书。

## 90.4 对任意比较点的间隙下降

给定 $y\in\operatorname{dom}f$，定义原复合问题的比较间隙

$$
G(x;y)=f(x)-f(y)+\langle B(y),x-y\rangle .
$$

它对 $x\in\operatorname{dom}f$ 为有限凸函数。由次梯度不等式和 $B$ 单调性，

$$
G(x_{k+1};y)\le\langle a_{k+1}+B(x_{k+1}),x_{k+1}-y\rangle
=\langle r_{k+1},x_{k+1}-y\rangle .
$$

用残差表达及与第89章相同的平方距离整理，将右侧乘以 $2\gamma$ 即给

$$
2\gamma G(x_{k+1};y)
\le E_k(y)-E_{k+1}(y)-\delta\|d_{k+1}\|^2+
2\gamma\langle e_k,x_{k+1}-y\rangle .
$$

这一不等式不要求 $y$ 为解。注意迭代输出 $x_{k+1}$ 由假设具有次梯度，因此都在 $\operatorname{dom} f$。定义平均输出 $\bar x_N=N^{-1}\sum_{k=0}^{N-1}x_{k+1}$，凸性保证它仍属于该定义域。

对 $k$ 求和并用凸性 $G(\bar x_N;y)\le N^{-1}\sum G(x_{k+1};y)$，从势函数下界、距离预算与总误差预算得

$$
G(\bar x_N;y)
\le\frac{E_0(y)+2\gamma S(R+\|x_*-y\|)}{2\gamma N}.
$$

特别若比较点集合 $\mathcal C\subset\operatorname{dom} f$ 为非空有界集合，包含 $x_*$，且 $\sup_{y\in\mathcal C}\|y-x_*\|\le D$，则限制间隙

$$
\sup_{y\in\mathcal C}G(\bar x_N;y)
\le\frac{(1+\theta)(\|x_0-x_*\|+D)^2+2\theta\|d_0\|^2+
2\gamma S(R+D)}{2\gamma N}.
$$

这里用前一章对势函数的上界，使右侧不再依赖具体比较点。精确 FRB 只需取 $S=0$。包含一个解的限制间隙非负：由 $-B(x_*)\in\partial f(x_*)$，有 $G(x;x_*)\ge0$。不过若比较域不包含所有必要方向，限制间隙为零并不必然保证精确包含；并且无界比较域上的全局上确界可以为无穷。本章的 $O(1/N)$ 上界明确仅针对有界比较域。

## 习题

<div data-mb-exercise="ch90-ex01">

对于合并误差模型，若 $\|\xi_k\|\le c/(k+2)^2$（$k\ge-1$），$\|\eta_k\|\le a/(k+1)^2$（$k\ge0$），求一个关于 $a,c$ 的显式误差总预算 $S$。

</div>
<div data-mb-exercise="ch90-ex02">

证明非负序列若满足 $h_{k+1}^2\le h_k^2+2b_kh_{k+1}$，其中 $b_k\ge0$，则 $h_{k+1}\le h_k+2b_k$。给出 $h_0=1$、$b_k=2^{-k-2}$ 时的统一上界。

</div>
<div data-mb-exercise="ch90-ex03">

对任意比较点 $y\in\operatorname{dom}f$，从次梯度和单调性不等式逐步推导第90.4节含 $G(x_{k+1};y)$ 的势函数关系，不使用 $y$ 是解。

</div>
<div data-mb-exercise="ch90-ex04">

设 $\|\widetilde B_{k+1}-B(x_{k+1})\|\le\varepsilon_{k+1}$ 为已知上界，说明怎样将实际可计算残差 $\widetilde r_{k+1}=a_{k+1}+\widetilde B_{k+1}$ 转化成真实残差证书；如果复合算子 $\mu$-强单调，给出距离证书。

</div>
<div data-mb-exercise="ch90-ex05">

取 $f=0$、$B(x_1,x_2)=(-x_2,x_1)$，计算 $G(x;y)$ 在半径 $D>0$ 的球形比较域上的上确界。说明其对该旋转例子如何度量距离，以及为什么无界域不能使用有限遍历间隙上界。

</div>

[本章习题解答](SOLUTIONS.md#第九十章)
