# 第十四章　不用逐点描出边界，也能量出周长

把一个方形里的所有有理坐标点删掉，留下的集合仍占满原来的面积。可若直接看拓扑边界，整个方形又都成了边界，因为它里面任意小的圆都同时遇到保留和删除的点。几何测度论需要一种不受这类零测改动影响的周长。本章用积分检验指示函数跨过界面时的跳跃；对光滑边界，它给回通常的曲面面积，而对复杂的集合仍可取极限和做近似。

## 14.1　导数没有点值时，怎样量它的大小

对开集 $\Omega\subseteq\mathbb R^d$ 和 $u\in L^1_{\rm loc}(\Omega)$，定义总变差
$$
\operatorname{Var}_\Omega(u)=
\sup\left\{\int_\Omega u\,\operatorname{div}\phi\,dx:
\phi\in C_c^1(\Omega;\mathbb R^d),\ |\phi(x)|\le1\right\}.
$$
由于 $\phi$ 和 $-\phi$ 都可用，积分也可加绝对值。若 $u\in L^1(\Omega)$ 且总变差有限，就称 $u\in BV(\Omega)$。对可测集 $E$，定义相对周长 $P(E;\Omega)=\operatorname{Var}_\Omega(\mathbf1_E)$；在全空间简写 $P(E)$。这个定义只取决于 $E$ 的几乎处处等价类。

**命题 14.1。** 若 $u_j\to u$ 于 $L^1_{\rm loc}(\Omega)$，则
$$
\operatorname{Var}_\Omega(u)\le\liminf_{j\to\infty}\operatorname{Var}_\Omega(u_j).
$$
若 $u\in C^2(\Omega)$，则 $\operatorname{Var}_\Omega(u)=\int_\Omega|\nabla u|$，两边允许同为无穷。

**证明。** 固定一个可用的 $\phi$，其散度在紧支撑上有界，因此积分随 $L^1_{\rm loc}$ 收敛；每项都不超过相应变差。先取下极限再取 $\phi$ 的上确界，得第一式。

光滑时，分部积分给 $\int u\operatorname{div}\phi=-\int\nabla u\cdot\phi\le\int|\nabla u|$。反向，任给紧集 $K\Subset\Omega$，取光滑截断 $\chi$，使 $0\le\chi\le1$，在 $K$ 上为一且具有紧支撑。测试场
$$
\phi_\epsilon=-\chi\,\frac{\nabla u}{\sqrt{\epsilon^2+|\nabla u|^2}}
$$
属于允许类，对应积分为 $\int\chi|\nabla u|^2/\sqrt{\epsilon^2+|\nabla u|^2}$。令 $\epsilon$ 降至零，这至少得到 $\int_K|\nabla u|$。用紧集递增穷尽 $\Omega$，得反向不等式。$\square$

## 14.2　光滑边界与盒子的校准

**命题 14.2。** 若 $E\Subset\Omega$ 是有紧致 $C^2$ 边界的开集，则
$$
P(E;\Omega)=\mathcal H^{d-1}(\partial E),
$$
其中 Hausdorff 测度按第 8 章归一化。

**证明。** 散度定理给 $\int_E\operatorname{div}\phi=\int_{\partial E}\phi\cdot\nu\,d\mathcal H^{d-1}$，每个测试场都给出不大于边界面积的值。为达到上界，在边界的局部图中将外单位法向 $\nu$ 沿图的横向坐标延拓，仍取单位向量；取有限个覆盖边界的图，用非负光滑权重相加，使权重在边界总和是一、在邻域总和不超过一，并在 $\Omega$ 内紧支撑。所得 $C^1$ 场在边界处等于 $\nu$，模长处处不超过一。代入散度定理即可。$\square$

轴向盒子 $E=\prod_{i=1}^d(a_i,b_i)$ 也给通常的各面面积之和。逐坐标用微积分基本定理，$\int_E\operatorname{div}\phi$ 等于各面对 $\phi\cdot\nu$ 的积分之和，所以有上界。为反向逼近，先每面只取远离边缘的紧子面，再在彼此不交的窄邻域选等于该面法向的测试场。舍去的边带面积可以任意小。这一步也解释为何不能把盒子的棱角再额外加一次。

## 14.3　磨平跳跃，不会凭空增加变差

令 $\rho_\epsilon$ 是标准非负光滑磨光核，支撑在半径 $\epsilon$ 的球内，积分为一，$u_\epsilon=\rho_\epsilon*u$。

**定理 14.3。** 若 $u\in BV(\mathbb R^d)$，则 $u_\epsilon\to u$ 于 $L^1$，
$$
\int_{\mathbb R^d}|\nabla u_\epsilon|\le \operatorname{Var}_{\mathbb R^d}(u),
\qquad
\lim_{\epsilon\downarrow0}\int_{\mathbb R^d}|\nabla u_\epsilon|=\operatorname{Var}_{\mathbb R^d}(u).
$$
且对任意位移 $h\in\mathbb R^d$，
$$
\|u(\cdot+h)-u\|_1\le |h|\operatorname{Var}_{\mathbb R^d}(u).
$$

**证明。** $L^1$ 中平移连续，所以将小平移以 $\rho_\epsilon$ 加权平均得到 $L^1$ 收敛。对测试场 $\phi$，Fubini 公式给
$$
\int u_\epsilon\operatorname{div}\phi
=\int u\,\operatorname{div}(\check\rho_\epsilon*\phi),
\qquad\check\rho_\epsilon(x)=\rho_\epsilon(-x).
$$
右边的卷积场仍紧支撑且模长不超过一，故磨光后的变差不增。光滑变差公式和下半连续性把上界变成极限恒等式。

对光滑的 $u_\epsilon$，
$$
u_\epsilon(x+h)-u_\epsilon(x)=\int_0^1\nabla u_\epsilon(x+t h)\cdot h\,dt.
$$
先取绝对值再积分，由平移不变性得到 $|h|\int|\nabla u_\epsilon|$ 的上界。令 $\epsilon\downarrow0$，平移后的函数也在 $L^1$ 收敛，得所求。$\square$

## 14.4　习题

<div data-mb-exercise="ch14-ex01">

**1.** 直接取允许的测试函数证明 $P((a,b);\mathbb R)=2$，其中 $a<b$。再说明将端点加入集合是否改变结果。

</div>

<div data-mb-exercise="ch14-ex02">

**2.** 令 $u=2\mathbf1_{(0,1)}+\mathbf1_{(1,3)}$。从定义计算 $\operatorname{Var}_{\mathbb R}(u)$，并与分别相加两个指示函数的变差作比较。

</div>

<div data-mb-exercise="ch14-ex03">

**3.** 从单位开方形删去 $\mathbb Q^2$，所得 $E$ 的拓扑边界是什么？求其周长，并说明这里为何不能再使用命题 14.2 的结论形式。

</div>

<div data-mb-exercise="ch14-ex04">

**4.** 对 $E=(0,2)\times(1,2)$ 与 $\Omega=(0,3)^2$，分别计算 $P(E;\Omega)$ 及 $P(E)$。给出能测到各条有效边的测试场构造。

</div>

<div data-mb-exercise="ch14-ex05">

**5.** 对 $u=\mathbf1_{(0,L)}$、$L>0$，直接计算平移差的 $L^1$ 范数。再证明当 $\epsilon<L/2$，任意标准非负磨光核给出的 $\int|u_\epsilon'|$ 恰等于 $2$。

</div>

[查看本章题解](SOLUTIONS.md#第十四章)
