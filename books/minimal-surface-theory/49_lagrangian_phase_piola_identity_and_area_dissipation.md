# 第四十九章　为什么沿相位修正环面的 Lagrange 图会降低面积

上一章把一张近仿射图多出来的面积与相位偏差联系起来。现在再问沿哪种变化推动势函数，面积一定会减少：变分原式碰到的是 Hessian，看起来会出现很复杂的导数。把复 Jacobian 的余子式拆成实部与虚部后，混合偏导的相消会把变分变成一个相位梯度的平方积分。这不仅给出下降方向，也说明这些闭合图上的驻点为何没有额外的非常相位分支。

## 49.1　同一个余子式的实部与虚部

保持第47–48章的记号 $H=A+D^2u$、$\theta(H)$、$v(H)$。另记
$$
   G=I+H^2,\qquad K=v(H)G^{-1},\qquad C=v(H)HG^{-1}.
$$
它们都是全环面上的周期矩阵场，$K$ 正定。对周期变分势 $\eta$，面积泛函 $V(u)=\int v(H)$ 的微分是
$$
              DV(u)[\eta]=\int C:D^2\eta .
\tag{49.1}
$$
这由对 $\log v=\tfrac12\log\det G$ 求导而来；$D G$ 中的两个因子 $HD^2\eta$ 与 $D^2\eta H$ 在迹内给相同的项，因为 $H$ 与 $G^{-1}$ 交换。

令局部复映射 $Z(x)=x+i(Ax+c+\nabla u(x))$，按 $M_{ij}=\partial_i Z_j$ 记其 Jacobian；$M=I+iH$ 对称。令 $Q_{ij}$ 为 $M$ 第 $i,j$ 项的代数余子式。因此 $Q=\det M\,M^{-1}$（对称性让逆的转置相同），并有
$$
              Q=e^{i\theta(H)}(K-iC),\qquad \sum_i\partial_i Q_{ij}=0.
\tag{49.2}
$$
第一式使用 $(I+iH)^{-1}=(I+H^2)^{-1}(I-iH)$。第二式是余子式的 **Piola 恒等式**：在行列式展开里，对第 $i$ 行消去之后剩下的每个偏导因子求 $\partial_i$；若求导落在第 $k$ 行，则它的二阶偏导可交换 $i,k$。与“消掉第 $k$ 行、求导落在第 $i$ 行”的对应项相比，其行排列交换了一次，符号相反，所以在 $\sum_i$ 中抵消。计算只用局部偏导，矩阵场和恒等式都可以下降到环面。

## 49.2　第一变分化成相位梯度

**命题 49.1（Hamiltonian 图变分的面积公式）。** 对任意光滑周期 $\eta$，
$$
                  DV(u)[\eta]=-\int (\nabla\eta)^{\mathsf T}K\nabla\theta(H).
\tag{49.3}
$$
若对任意这样的势变化都驻定，图必为固定斜率类中的仿射截面。

**证明。** 把 (49.2) 的第一式代入第二式，先展开偏导，再乘 $e^{-i\theta(H)}$ 并取虚部，在每一列得到 $\sum_i\partial_i C_{ij}=\sum_i K_{ij}\partial_i\theta(H)$。对 (49.1) 分部积分并用 $K$ 对称，得到 (49.3)；周期条件使边界项相消。取 $\eta=\theta(H)-\int\theta(H)$，驻定性迫使 $\int (\nabla\theta(H))^{\mathsf T}K\nabla\theta(H)=0$。因 $K$ 正定、相位光滑，$\theta(H)$ 为常数。最后用第47章的常相位刚性，得到仿射图。$\square$

这里的驻定指保持图的 Lagrange 形式、只改周期势的变分。相位有全局实提升，是将它本身用作变分势的关键；这一步不能搬到任意相位只按 $2\pi$ 定义的情形。

## 49.3　在保持小 Hessian 的时间段内，面积差指数衰减

设已经有一条光滑的周期势轨迹，满足
$$
   \partial_t u=\theta(H)-\int\theta(H).
\tag{49.4}
$$
减去常值只固定势函数的平均，不改变其梯度。链式法则和 (49.3) 给
$$
 \frac d{dt} E(u(t))
                   =-\int (\nabla\theta(H))^{\mathsf T}K\nabla\theta(H)\le0 .
\tag{49.5}
$$
相位本身满足 $\partial_t\theta=\operatorname{tr}(G^{-1}D^2\theta)$，是沿该轨迹的一条线性抛物方程；这里系数 $G^{-1}$ 随 $x,t$ 变化。

**定理 49.2（小扰动区域内的条件衰减）。** 若在整个考察时段内都满足定理 48.2 的 Hessian 假设，则存在只依赖 $A,n$ 的 $\lambda>0$，使 $E(u(t))\le e^{-\lambda t}E(u(0))$。

**证明。** 此时 $K\succeq[1+(a+1)^2]^{-1}I=:\kappa_* I$，因为 $v(H)\ge1$。周期 Poincaré 不等式给 $\|\nabla\theta\|_2^2\ge(2\pi)^2\|\theta-\int\theta\|_2^2$。相位的均值零投影不改变 $L_Au$，并且不会放大余项的 $L^2$ 范数；应用 (48.1)–(48.2) 得 $\|\theta-\int\theta\|_2\ge(m_A/2)\|D^2u\|_2$。再用 (48.3) 的上界 $\beta=9V_*/8$，所以
$$
  E'(t)\le-\frac{\kappa_*(2\pi)^2(m_A/2)^2}{\beta}\,E(t).
$$
乘上相应积分因子后立即得结论。$\square$

这个结论以一条持续满足小 Hessian 的光滑解已存在为条件，既不证明全局存在，也没有用面积递减替代小量条件。后者控制的是逐点弯曲，不能单靠 $L^2$ 的面积证书推出。

## 习题

<div data-mb-exercise="ch49-ex01">

**49.1　一维怎么检查变分符号。** 令 $n=1$，以实函数 $H$ 表示 Hessian 加斜率。直接算 $C'$、$K\theta'$，并检查它们相等。

</div>

<div data-mb-exercise="ch49-ex02">

**49.2　最高相位不能凭空变得更高。** 在光滑周期轨迹上由 (49.4) 推出相位方程，并说明其全局最大值和最小值分别如何变化。可在有限时间区间内使用抛物最大值原理。

</div>

<div data-mb-exercise="ch49-ex03">

**49.3　只改变修正的步速。** 若改用 $\partial_tu=s(t)(\theta-\int\theta)$，其中 $s(t)\ge0$ 连续，且小 Hessian 假设始终成立，写出替代 (49.5) 的耗散公式和相应面积差上界。

</div>

<div data-mb-exercise="ch49-ex04">

**49.4　线性化看各方向怎样衰减。** 在仿射图 $u=0$ 处线性化 (49.4)。对初始模式 $\epsilon\cos(2\pi k\cdot x)$ 求线性化轨迹，并用第47章二阶变分说明面积差的二次项以什么指数率衰减。

</div>

<div data-mb-exercise="ch49-ex05">

**49.5　只要求有限的 Hessian 界。** 若在时段 $[0,T]$ 上有 $\|H(x,t)\|_{\rm op}\le B$，但没有小扰动条件，证明 $\int_0^T\int|\nabla\theta|^2\,dx\,dt\le(1+B^2)E(u(0))$。这一证书是否直接蕴含指数衰减？

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
