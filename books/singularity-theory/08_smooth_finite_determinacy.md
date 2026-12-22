# 第八章　多元光滑芽的有限决定性

一元时可以把高阶因子吸收进一次坐标变换。多元时，单凭最低次齐次项一般做不到这一点，但有一个可算的替代问题：所有足够高次的单项式，能否写成各方向导数乘上足够小的坐标速度？若能，就把原函数和扰动函数用一条直线连起来，再沿着这条线不断调整坐标。本章给出真正的光滑变换，不只是逐阶匹配 Taylor 系数；证明也说明为什么速度必须在原点至少二阶消失。

## 8.1　把高阶余项放进导数理想

记 $\mathcal E_n$ 为 $\mathbb R^n$ 原点处光滑实函数芽的环，$\mathfrak m$ 为在原点消失的芽的理想。若 $d\ge1$，$\mathfrak m^d$ 由所有 $d$ 次单项式 $x^\alpha$ 生成，恰由原点各低于 $d$ 阶 Taylor 系数皆为零的芽组成。一个方向的包含来自乘积法则；反向可沿线段 $s\mapsto sx$ 对 $s$ 用带积分余项的 Taylor 公式，把第 $d$ 阶方向导数按多重指标展开，得到
$$
g(x)=\sum_{|\alpha|=d}x^\alpha
\frac{d}{\alpha!}\int_0^1(1-s)^{d-1}(\partial^\alpha g)(sx)\,ds .
$$
因此 $\partial_i(\mathfrak m^{d+1})\subseteq\mathfrak m^d$，即使芽含有非零平坦余项也一样。

写 $J_f=(\partial_1 f,\ldots,\partial_n f)$。称 $f$ **$k$ 阶右决定**，如果任何与它拥有相同 $k$ 阶 Taylor 多项式的光滑芽，都与它右等价：存在固定原点的局部光滑微分同胚 $\phi$，使 $g\circ\phi=f$。这既不允许移动原点，也不把在目标中加常数当作等价。

**定理 8.1（导数理想中的充分判据）。** 若
$$
\mathfrak m^{k+1}\subseteq \mathfrak m^2 J_f,
\tag{8.1}
$$
则 $f$ 是 $k$ 阶右决定的。坐标变换还可取 $D\phi(0)=I$。

**证明。** 设 $g=f+h$，$h\in\mathfrak m^{k+1}$。将全部 $k+1$ 次单项式排成列向量 $H$。由 (8.1)，可写 $H=A\nabla f$，其中矩阵 $A$ 的各项在 $\mathfrak m^2$ 中。于是 $A\nabla h$ 的各项属于 $\mathfrak m^{k+2}$，而 $\mathfrak m^{k+2}=\mathfrak m\,\mathfrak m^{k+1}$，因此存在各项在 $\mathfrak m$ 中的方阵 $B$，使 $A\nabla h=BH$。记 $f_t=f+t h$，则
$$
A\nabla f_t=(I+t B)H .
$$
因为 $B(0)=0$，在 $t\in[0,1]$ 的一个共同原点邻域内，$I+t B(x)$ 可逆。取 $h=c^{\mathsf T}H$，得到
$$
h=a_t^{\mathsf T}\nabla f_t,\qquad
a_t^{\mathsf T}=c^{\mathsf T}(I+t B)^{-1}A .
$$
向量场 $a_t$ 关于 $(t,x)$ 光滑，且在原点统一为二阶消失。

令 $\dot\phi_t(x)=-a_t(\phi_t(x))$，$\phi_0(x)=x$。缩小原点邻域后，解在整个 $[0,1]$ 上存在：在小球里有统一界 $|a_t(z)|\le C|z|^2$，因而从足够小的半径出发，比较标量方程 $\dot r=C r^2$ 可使轨道留在球里直到时间 $1$。原点是固定点，且 $Da_t(0)=0$，流对初值的导数方程给 $D\phi_t(0)=I$。每个 $\phi_t$ 在原点附近均为局部微分同胚。最后沿流求导，
$$
\frac{d}{dt}f_t(\phi_t(x))
=\bigl(h-\nabla f_t^{\mathsf T}a_t\bigr)(\phi_t(x))=0 .
$$
取 $t=1$，即得 $g\circ\phi_1=f$。$\square$

证明的关键不是把同一组乘子机械用于所有 $f_t$，而是用 $I+t B$ 修正它们。单项式列 $H$ 同时控制了所有高阶余项，使修正在参数全程一致可逆。

## 8.2　用有限维局部代数估计决定阶

**推论 8.2（由 Jacobian 商的维数取得一阶数）。** 若 $f$ 在原点有临界点，且 $\mathcal Q_f=\mathcal E_n/J_f$ 的实向量空间维数为有限数 $\mu$，则 $\mathfrak m^\mu\subseteq J_f$，从而 $f$ 是 $(\mu+1)$ 阶右决定的。

**证明。** 记 $Q=\mathcal Q_f$，它是局部环，极大理想 $\mathfrak m_Q$ 为 $\mathfrak m$ 的像。看有限维子空间链 $Q\supseteq\mathfrak m_Q\supseteq\mathfrak m_Q^2\supseteq\cdots$。若某处停住，稳定项 $W$ 满足 $\mathfrak m_Q W=W$。取 $W$ 的有限实向量空间基 $w_1,\ldots,w_s$，将每个 $w_i$ 写成极大理想元素乘这些基向量的线性组合。于是 $(I-C)w=0$，其中 $C$ 各项位于 $\mathfrak m_Q$。行列式模极大理想是 $1$，故为单位，推出 $w=0$。所以每一步只要尚未到零，维数就严格降至少一；于是 $\mathfrak m_Q^\mu=0$。拉回得 $\mathfrak m^\mu\subseteq J_f$，乘以 $\mathfrak m^2$ 后满足 $k=\mu+1$ 的 (8.1)。$\square$

**例 8.3（找够了单项式便不必数完整个商）。** 对 $f=x^4+y^4$，$J_f=(x^3,y^3)$，任何五次单项式至少有一个变量的幂次达到 $3$，剩下的乘子为二次。所以 (8.1) 用 $k=4$ 就够了。另一方面，原函数和零芽同有零的三阶 Taylor 多项式，却不右等价。因此此处的最小决定阶是 $4$，显著低于推论 8.2 的通用界 $10$：商的九个基向量是 $x^iy^j$（$0\le i,j\le2$）。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 对 $f=x^3+xy^2$，证明 $\mathfrak m^3\subseteq\mathfrak m J_f$，求 Jacobian 商的一组基与 $\mu$，并求 $f$ 的最小决定阶。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 对 $f=x^5+y^7$，求最小的 $k$ 使 (8.1) 成立；再用去掉一个纯幂项的方法给最小决定阶的下界。是否由此已经得到最小决定阶的确切值？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 对二元芽 $f=x^2$，证明不存在有限决定阶。要求为每个 $k$ 构造一个具有相同 $k$ 阶 Taylor 多项式的反例，并指出右等价所保留的可检查性质。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 设 $g=(1+y^3)x^2+2xy^4+y^4+y^6$。先用 (8.1) 证明它和 $f=x^2+y^4$ 右等价，再通过先配方、后吸收一元因子写出显式的正向坐标 $(x,y)\mapsto(u,v)$，满足 $g=u^2+v^4$，并核对它在原点的导数。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 设 $f(x_1,\ldots,x_n)=x_1^{a_1}+\cdots+x_n^{a_n}$，$a_i\ge2$。令 $A_{\max}=\max_i a_i$，$D=\sum_i(a_i-2)$。证明
$$
k=\max\{A_{\max},D\}
$$
总满足 (8.1)，且当 $D\le A_{\max}$ 时，这个 $k$ 确是最小决定阶。

</div>
