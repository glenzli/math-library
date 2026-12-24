# 第二十五章　中点方程只解到一个容差，辛性还剩多少

隐式中点法每步要解一个方程。实际计算可以把输出值代回方程，看到残差已经比容差小，就交出这一步。但辛性比较的是相邻初值的位移：如果两个相邻点的残差相差很大，点本身接近精确答案，并不保证它们围成的面积保得好。

**先修。** 多元链式法则、Hessian 的对称性与[辛 Runge–Kutta](09_symplectic_runge_kutta_and_quadratic_invariants.md)。

## 25.1　把残差代入两条切向量

在 $\mathbb R^{2n}$ 上固定

$$
J=\begin{pmatrix}0&I\\-I&0\end{pmatrix},
\qquad \Omega(v,w)=v^{\mathsf T}Jw,\qquad X_H=J\nabla H.
$$

设 $H$ 在涉及的中点邻域为 $C^2$，$\Psi$ 是一张 $C^1$ 的近似步映射。固定步长 $h$，用

$$
m(z)=\frac{z+\Psi(z)}2,\qquad d(z)=\Psi(z)-z,\qquad
r(z)=d(z)-hJ\nabla H(m(z))
$$

分别记中点、位移和有符号残差。辛亏损矩阵定义为 $\mathcal E(z)=D\Psi(z)^{\mathsf T}JD\Psi(z)-J$。

**定理 25.1（辛亏损的精确恒等式）。** 在上述定义域上，

$$
\mathcal E=(Dm)^{\mathsf T}JDr+(Dr)^{\mathsf T}JDm. \tag{25.1}
$$

特别地，使用欧氏算子范数时，$\|\mathcal E\|\le 2\|Dm\|\,\|Dr\|$。

**证明。** $\Psi=m+d/2$，输入恒等映射是 $m-d/2$，两次展开后，同类的两项互相抵消，只留下

$$
\mathcal E=(Dm)^{\mathsf T}JDd+(Dd)^{\mathsf T}JDm.
$$

链式法则给出 $Dd=hJS Dm+Dr$，其中 $S=\nabla^2H(m)$。由于 $S=S^{\mathsf T}$，$(JS)^{\mathsf T}J+J(JS)=S-S=0$，故含 $h$ 的两项消掉，恰余 (25.1)。最后用 $\|J\|=1$ 估计这两项。$\square$

若 $r=0$，就重新得到精确中点法是辛的，非退化性也随等式自动给出。但 $r$ 不必处处为零：常量残差的导数为零，同样不产生辛亏损。

## 25.2　小残差能保证什么，不能保证什么

设对固定 $z$，精确中点输出 $y_\star$ 和近似输出 $\Psi(z)$ 的连线所对应的所有中点都落在一个 Hessian 范数不超过 $L$ 的区域。当 $\rho=|h|L/2<1$ 时，

$$
(1-\rho)\|\Psi(z)-y_\star\|\le \|r(z)\|. \tag{25.2}
$$

事实上，$y\mapsto z+hJ\nabla H((z+y)/2)$ 在这条线段上的 Lipschitz 常数至多 $\rho$。用两个输出各自的更新式相减，再把含 $\rho$ 的项移到左边即可。因此残差容差的确能控制**一步输出误差**，但 (25.1) 要的是另一条信息。

取一自由度和 $H=0$，令 $\epsilon>0$ 以及

$$
\Psi_\epsilon(q,p)=\left(q+\frac{\epsilon}{2}\sin(q/\epsilon),\ p\right).
$$

其残差在全平面不超过 $\epsilon/2$。第一坐标的导数却是 $1+\frac12\cos(q/\epsilon)$，处处至少 $1/2$，所以这是光滑微分同胚；在 $q=0$ 的面积乘子恒为 $3/2$。这不是因为映射折叠了，而是因为**尽管每一点的值都很准，很近的两点误差仍可不同**。仅凭 $\|r\|_\infty$ 小不能推出 $\|\mathcal E\|_\infty$ 小。

## 25.3　什么时候非零残差仍能保辛

若 $z\mapsto m(z)$ 在一点附近可逆，以 $m$ 当坐标，并写 $s(m)=r(z(m))$。从 $Dr=(Ds)Dm$ 和 (25.1) 得

$$
\mathcal E=(Dm)^{\mathsf T}\bigl(JDs+(Ds)^{\mathsf T}J\bigr)Dm.
$$

所以这时恰在 $JDs$ 对称时没有辛亏损。也就是说，一形式 $\Omega(s,\cdot)=(-Js)\cdot dm$ 是闭的；在足够小的球上，它就是 $dU$。于是

$$
s(m)=J\nabla U(m),\qquad d=J\nabla(hH+U)(m).
$$

这种误差等同于把中点规则里用的函数从 $hH$ 换成 $hH+U$，没有破坏辛形式，但仍可能改变轨道或者原来的能量。

例如若 $H$ 是至多二次的多项式，线段两个端点的能量差恰等于中点梯度与位移的内积。因此

$$
H(\Psi(z))-H(z)=\nabla H(m)\cdot r. \tag{25.3}
$$

右边把辛性与原能量分开：在 (25.1) 中消掉的是残差的反对称导数，在 (25.3) 中出现的却是残差沿梯度方向的分量。下一章用振子和固定轮数求解，把这两个检验都做成可算式。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 当 $H=0$、$r$ 是给定常向量时，求 $\Psi$；既用 (25.1)，也直接拉回 $\Omega$ 检查其辛性。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 对一自由度的 $H=0$，比较 $(q,p)\mapsto(q,p+\epsilon g(q))$ 与 $(q,p)\mapsto(q,(1+\epsilon)p)$。其中 $g$ 为 $C^1$，$0<|\epsilon|<1$。各自的辛亏损是什么？

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 取 $H=(q^2+p^2)/2$，在步方程中加常残差 $r=(\epsilon,0)$。从原点求新输出与能量改变量，并解释为何这不违背 (25.1)。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 设 $H\in C^3$，在某紧初值集周围 (25.2) 的 $L$ 一致有效，且 $\|r\|\le C|h|^3$。说明这一步不会破坏中点法的二阶局部精度；为什么这仍不是辛亏损的二阶界？

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 在一自由度的中点坐标 $(u,v)$ 中，取 $s(u,v)=(au,bv)$，$|a|,|b|<2$。当 $H=0$ 时求没有辛亏损的条件，并在成立时写出 $U$。

</div>
