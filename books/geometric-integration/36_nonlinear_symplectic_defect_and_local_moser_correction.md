# 第三十六章　每一点的 Jacobian 都修成辛矩阵，为什么还得重新找一张映射

若一步映射不严格保辛，我们可以算出其每一点的辛亏损矩阵。然而这些矩阵不是彼此独立的：它们来自一张共同的非线性映射，行与列之间含有混合偏导的相容条件。线性矩阵回缩不能保证保持这种相容性。要修正整个数值步，应先比较闭二形式，再用一个实际向量场的流产生新的坐标变换；这样既消除亏损，也保住原有的一步精度。

## 36.1 逐点线性修正可能不是任何映射的导数

取二维开域 $\lvert q\rvert<1$，令 $\lvert\epsilon\rvert<1/4$ 且 $\epsilon\ne0$。考虑光滑微分同胚

$$
F(q,p)=\big(q,(1+\epsilon q)p\big),\qquad
DF=\begin{pmatrix}1&0\\\epsilon p&1+\epsilon q\end{pmatrix}.
$$

按[上一章的二维修正](35_symplectic_polar_correction_and_reversibility.md)，逐点相乘得到行列式恒为一的矩阵场

$$
M(q,p)=\frac1{\sqrt{1+\epsilon q}}
\begin{pmatrix}1&0\\\epsilon p&1+\epsilon q\end{pmatrix}.
$$

若在某个开邻域内存在 $\widehat F$ 使 $D\widehat F=M$，由 $M$ 光滑知 $\widehat F$ 至少为 $C^2$。其第二坐标应满足混合偏导相等，然而

$$
\partial_p M_{21}=\frac{\epsilon}{\sqrt{1+\epsilon q}},
\qquad
\partial_q M_{22}=\frac{\epsilon}{2\sqrt{1+\epsilon q}}.
$$

两者处处不相等。因此连局部映射也不存在。这不否定线性辛修正，而是说明点态矩阵上的条件比整张导数矩阵场的可积条件弱。下面换一种构造。

## 36.2 径向积分给出辛亏损的原形式

在 $\mathbb R^{2n}$ 的以原点为中心的开球 $U=B_R$ 上，取标准辛形式 $\omega_0$，并设 $F$ 是光滑的局部微分同胚。定义

$$
\delta=F^*\omega_0-\omega_0,\qquad
\omega_t=\omega_0+t\delta,\quad 0\le t\le1.
$$

拉回与外微分交换，因此 $d\delta=0$。在星形域 $U$ 上取一形式

$$
\alpha_x(v)=\int_0^1 s\,\delta_{sx}(x,v)\,ds.
\tag{36.1}
$$

它满足 $d\alpha=\delta$。为核对此等式，记 $H_s(x)=sx$。将 $\delta$ 沿径向映射 $H:U\times[0,1]\to U$ 拉回，分成不含 $ds$ 的二形式 $\delta_s=H_s^*\delta$ 与含 $ds$ 的项 $ds\wedge\gamma_s$，其中 $\gamma_s(v)=s\delta_{sx}(x,v)$。因为总外微分为零，取 $ds$ 的系数得 $\partial_s\delta_s=d_x\gamma_s$。积分并用常映射的二形式拉回为零，得到 $d\alpha=\delta_1-\delta_0=\delta$。

若所有点的二形式矩阵亏损 $\|\delta_x\|\le\eta<1$（取 Euclidean 算子范数），则 $\omega_t$ 的矩阵 $J+t\delta_x$ 可逆，逆范数至多 $(1-\eta)^{-1}$。同时对 $\|x\|\le R$，

$$
\|\alpha_x\|\le \frac R2\,\eta.
$$

所以可借非退化性定义一个随 $t$ 变化的光滑向量场 $X_t$：

$$
\iota_{X_t}\omega_t=-\alpha.
\tag{36.2}
$$

其速度范数至多 $R\eta/[2(1-\eta)]$。若 $0<r<R$ 并取亏损足够小使该上界严格小于 $R-r$，则从 $B_r$ 出发的解在整个 $0\le t\le1$ 期间留在 $U$ 的一个较小闭球内，光滑流存在至时间一。记流为 $\Psi_t$，初值为恒等映射。

## 36.3 实际流修正的保辛证明及一步误差

对时间依赖的拉回使用流的微分公式与 Cartan 恒等式，并利用 $d\omega_t=0$，得

$$
\frac d{dt}\Psi_t^*\omega_t
=\Psi_t^*\big(\delta+\mathcal L_{X_t}\omega_t\big)
=\Psi_t^*\big(\delta+d\iota_{X_t}\omega_t\big)
=\Psi_t^*(\delta-d\alpha)=0.
$$

由 $\Psi_0^*\omega_0=\omega_0$，可得 $\Psi_1^*\omega_1=\omega_0$。因此

$$
\widehat F=F\circ\Psi_1,\qquad
\widehat F^*\omega_0=\Psi_1^*F^*\omega_0=\omega_0.
\tag{36.3}
$$

这就是局部 Moser 校正。它并非任意选一个辛矩阵代入，而是让一张实际流的拉回纠正闭二形式。由于流速度的上界，$\|\Psi_1-\operatorname{id}\|_{C^0(B_r)}\le R\eta/[2(1-\eta)]$。

若数值步 $F_h$ 在固定稍大球上与精确辛流 $\Phi_h$ 一致满足 $\|F_h-\Phi_h\|_{C^1}=O(h^{p+1})$，且精确流导数一致有界，则展开两份 Jacobian 可知 $\|F_h^*\omega_0-\omega_0\|_{C^0}=O(h^{p+1})$。各步 $F_h$ 假设光滑，径向一形式与场均可构造，足够小的 $h$ 保证修正流存在，且

$$
\|\widehat F_h-\Phi_h\|_{C^0(B_r)}
\le \|DF_h\|_{C^0(B_R)}\|\Psi_1-\operatorname{id}\|_{C^0(B_r)}
+\|F_h-\Phi_h\|_{C^0(B_r)}
=O(h^{p+1}).
$$

故名义时间不变、一步误差阶不变。这里不能将 $C^1$ 近似降格为仅点态值接近；[中点残差的例子](25_implicit_midpoint_residual_and_symplectic_defect.md)已经表明，小的值误差不必给小辛亏损。也不宣称这种局部修正自动满足时间反演、能量守恒或全局同胚性：径向选择本身依赖局部坐标，并且修正流只证明在较小球上存在。

## 36.4 常矩阵情形回到线性辛回缩

若 $F(x)=Ax$，令 $B=A^\#A$、$D=B-I_{2n}$。亏损为常二形式，矩阵 $\Delta=JD$。故 (36.1) 化为 $\alpha_x(v)=x^{\mathsf T}\Delta v/2$。式 (36.2) 给出

$$
X_t(x)=-\frac12(J+t\Delta)^{-1}\Delta x
=-\frac12(I_{2n}+tD)^{-1}Dx.
$$

系数在不同时刻都是同一个 $D$ 的解析函数，彼此交换。当 $\|D\|<1$ 时，验证初值和导数就得到

$$
\Psi_t(x)=(I_{2n}+tD)^{-1/2}x.
$$

于是 $\widehat F(x)=A(A^\#A)^{-1/2}x$，正是上一章的线性校正。两者的关系来自径向取原形式，而非把一般非线性 Jacobian 各自独立地套入同一矩阵公式。

## 36.5 非常量面积亏损的明算

对本章 36.1 的 $F(q,p)$，设 $\omega_0=dq\wedge dp$，则 $\delta=\epsilon q\,dq\wedge dp$。从径向原形式得到

$$
\alpha=\frac{\epsilon q}{3}(q\,dp-p\,dq),\qquad
X_t(q,p)=-\frac{\epsilon q}{3(1+t\epsilon q)}(q,p).
$$

向量场沿径向运动。从初值 $(q_0,p_0)$ 出发，可写为 $(q,p)=\rho(t)(q_0,p_0)$。代入常微分方程并求导检验，得到隐式守恒式

$$
\rho(t)^2+\frac23t\epsilon q_0\rho(t)^3=1,\qquad \rho(0)=1.
$$

当 $\lvert\epsilon q_0\rvert$ 足够小时，由隐函数定理得到在 $\rho=1$ 附近的连续正根；亦可直接使用上一节的流存在证明。取 $t=1$ 给出具体的非线性修正，而不需要构造 36.1 中不可积的矩阵场。另一方面，若利用这个例子保留第一坐标的特殊结构，也可选另一种校正 $\Psi(q,p)=(q,p/(1+\epsilon q))$，使 $F\circ\Psi$ 直接等于恒等。两种修正都合理，说明保持辛形式的条件本身并不能决定唯一的数值步。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 对二维闭形式 $\delta=g(q,p)dq\wedge dp$，用 (36.1) 求径向原形式。若 $g$ 是次数为 $m\ge0$ 的齐次多项式，写出积分的显式结果并验证外微分。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 取 $F(q,p)=(f(q),p)$，其中 $f$ 光滑且 $f'(q)>0$，在定义域内比较逐点线性修正后的矩阵场与整张映射真正的辛修正。逐点修正什么时候确为某个局部映射的 Jacobian？

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 在 $R=2,r=1$ 的球上，给出利用速度上界保证 Moser 流收缩域内存在至时间一的 $\eta$ 的严格上界。$\eta=1/4$ 时最大位移的估计值是多少？

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 取 36.5 的非常量面积例子，证明 $\rho_t$ 的隐式方程在 $q_0=0$ 时及 $t=0$ 时给出正确初值，并对 $\epsilon$ 作一阶展开，写出 $\widehat F$ 的一阶修正。直接用一阶散度检验面积亏损抵消。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 假设两数值步 $F_h,G_h$ 均为同一个精确辛流的 $C^1$ 局部 $p$ 阶近似。在相同的适用小球上分别作上述径向校正。证明二者修正映射之差为 $O(h^{p+1})$。说明这个结论为什么不足以证明两者的长期轨道相同。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
