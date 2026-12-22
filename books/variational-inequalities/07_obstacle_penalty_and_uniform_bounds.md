# 第七章　允许膜稍微穿过障碍，最多会穿进去多少

为了满足障碍约束，上一章在一整族可行膜形中找最小能量。另一种做法是不先禁止穿过障碍，而是规定穿过去就要交一笔平方费用。这样得到的是一条对所有测试方向都成立的方程；付出的代价是解还可能违反原约束。本章用障碍自身的 Laplace 数据估计这段穿透，并给出罚解与原解之间的能量误差。

## 7.1 让违规的那一部分产生反力

沿用第六章的 $\Omega,\psi,f,\mathfrak a,E,u$，对 $\epsilon>0$ 定义全空间上的能量
$$
E_\epsilon(v)=E(v)+\frac{1}{2\epsilon}\int_\Omega(\psi-v)_+^2,\qquad v\in H_0^1(\Omega).
$$
这里 $\epsilon$ 影响的是罚强度，而不是网格宽度。**命题 7.1（平方罚方程）。** $E_\epsilon$ 有唯一最小点 $u_\epsilon$。置 $\lambda_\epsilon=(\psi-u_\epsilon)_+/\epsilon$，则 $\lambda_\epsilon\in L^2$，并且
$$
\mathfrak a(u_\epsilon,w)=(f,w)+\int_\Omega\lambda_\epsilon w\quad
(w\in H_0^1(\Omega)),\qquad u_\epsilon\le u .
\tag{7.1}
$$

**证明。** 由 Poincaré 不等式和 Cauchy–Schwarz，$E_\epsilon$ 有下界。罚项凸，而梯度平方项在中点的严格凸差为 $\frac18\|\nabla(v_1-v_2)\|_2^2$。因此任意极小序列在梯度范数下是 Cauchy 序列：两项能量趋向同一个下确界时，中点能量不能再低于下确界。由 $H_0^1$ 完备性和罚能量关于 $L^2$ 收敛的连续性，极小点存在，严格凸性同时给唯一性。对实标量 $s$，函数 $s\mapsto(\psi-s)_+^2/2$ 的导数是 $-(\psi-s)_+$，导数是 $1$-Lipschitz 的；逐点 Taylor 余项有 $|h|^2/2$ 上界，故积分后的方向导数可用来求方程。这给出（7.1）的等式。

取 $w=(u_\epsilon-u)_+\in H_0^1$。在 $w>0$ 的地方，$u_\epsilon>u\ge\psi$，故 $\lambda_\epsilon=0$，从而 $\mathfrak a(u_\epsilon,w)=(f,w)$。原障碍解可用 $u+w$ 检验变分不等式，故 $\mathfrak a(u,w)\ge(f,w)$。相减并用截断公式得到 $\|\nabla w\|_2^2\le0$，所以 $u_\epsilon\le u$。

## 7.2 由障碍的已知数据约束穿透

**定理 7.2（均匀误差与反力界）。** 在第六章条件之外，设 $f\in L^\infty(\Omega)$，且 $g=-\Delta\psi$ 在分布意义由 $L^\infty(\Omega)$ 函数表示。令
$$
M=\|(g-f)_+\|_\infty .
$$
则对每个 $\epsilon>0$，
$$
0\le\lambda_\epsilon\le M,\qquad 0\le u-u_\epsilon\le\epsilon M\quad\text{几乎处处}.
\tag{7.2}
$$
原反力 $-\Delta u-f$ 可由某个 $L^\infty$ 函数 $\lambda$ 表示，且 $0\le\lambda\le M$。这里是常数上界，不是声称已证明相应的逐点数据上界。

**证明。** 取 $w=(\psi-u_\epsilon-\epsilon M)_+$。由于 $\psi-u_\epsilon$ 为零迹且截断在零值处为零，$w\in H_0^1$。将 $g=-\Delta\psi$ 的弱公式减去（7.1），再用截断公式，
$$
\|\nabla w\|_2^2=\mathfrak a(\psi-u_\epsilon,w)
=\int_\Omega(g-f-\lambda_\epsilon)w.
$$
在 $w>0$ 的地方有 $\lambda_\epsilon>M\ge g-f$，而其余地方 $w=0$，所以积分至多为零。由此 $w=0$，得到 $\psi-u_\epsilon\le\epsilon M$ 和 $\lambda_\epsilon\le M$。此时 $u_\epsilon+\epsilon M$ 已经位于障碍上面，其边界迹非负，并由（7.1）给出对非负测试函数的弱超解不等式。用第六章练习 6.5 的最小超解比较结论，再结合 $u_\epsilon\le u$，得到（7.2）的第二式。

现在取任意趋于零的正 $\epsilon$ 序列。由 $E_\epsilon(u_\epsilon)\le E_\epsilon(u)=E(u)$、罚项非负及 Poincaré 不等式，$u_\epsilon$ 在 $H_0^1$ 中有统一范数界；又（7.2）使 $u_\epsilon$ 在 $L^2$ 上趋于 $u$。于是取梯度空间的一个弱收敛子列，其极限必为 $u$。同一子列可再令 $\lambda_\epsilon$ 在 $L^\infty$ 中弱星收敛到一个 $0\le\lambda\le M$ 的函数（有界性以及 $L^1$ 的可分性允许抽取子列）。在（7.1）中取极限：$H_0^1$ 测试函数属于 $L^1$，故 $\mathfrak a(u,w)-(f,w)=\int\lambda w$。这正是唯一的原反力。对这种罚函数及更一般的罚近似，可参阅 [Alphonse 与 Wachsmuth 的原论文](https://epubs.siam.org/doi/full/10.1137/24M172202X)；这里仅推导给定障碍与载荷时对状态及反力的界，不讨论解映射的可微性。

## 7.3 用反力计算梯度误差

**命题 7.3（定量能量误差）。** 在定理 7.2 的条件下，
$$
\|\nabla(u-u_\epsilon)\|_2\le \frac{\sqrt\epsilon}{2}\|\lambda\|_2 .
\tag{7.3}
$$

**证明。** 令 $e=u-u_\epsilon\ge0$。两条弱方程相减后用 $e$ 测试，得到 $\|\nabla e\|_2^2=\int(\lambda-\lambda_\epsilon)e$。由原互补式和 $\lambda\ge0,u-\psi\ge0$，在 $\lambda>0$ 的地方 $u=\psi$，所以在那里 $e=\epsilon\lambda_\epsilon$。在 $\lambda_\epsilon>0$ 的地方，$e=u-u_\epsilon\ge\psi-u_\epsilon=\epsilon\lambda_\epsilon$。因此
$$
\|\nabla e\|_2^2\le
\epsilon(\langle\lambda,\lambda_\epsilon\rangle_{L^2}-\|\lambda_\epsilon\|_2^2)
=\epsilon\left(\frac14\|\lambda\|_2^2-\|\lambda_\epsilon-\lambda/2\|_2^2\right)
\le\frac{\epsilon}{4}\|\lambda\|_2^2 .
$$
取平方根即得。这里分别用到了原问题的精确互补，以及罚问题上已知的穿透大小；只说罚能量有界并不能直接推出这个常数。

**例题 7.4（穿透量真的与 $\epsilon$ 同阶）。** 在区间 $(0,L)$ 取 $\psi=0$、$f=-G$，$G>0$。原解为 $u=0$，反力 $\lambda=G$。设
$$
u_\epsilon(x)=-\epsilon G\left(1-\frac{\cosh((x-L/2)/\sqrt\epsilon)}{\cosh(L/(2\sqrt\epsilon))}\right).
$$
它两端为零，内部为负，所以罚方程化成 $-u_\epsilon''+u_\epsilon/\epsilon=-G$，代入可核对。由唯一性，这就是罚解。最大穿透在中点，为 $\epsilon G(1-1/\cosh(L/(2\sqrt\epsilon)))$，除以 $\epsilon$ 趋近 $G$。因此（7.2）的 $O(\epsilon)$ 穿透率对一般光滑数据不能统一改成 $o(\epsilon)$。这没有说（7.3）的梯度率在这个特定例子中也取最坏情形。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　给例题 7.4 的罚解，求 $\lambda_\epsilon(x)$，再算它在整个区间上的积分。对固定内部点与对端点分别取 $\epsilon\downarrow0$，说明为什么不能指望 $\lambda_\epsilon$ 在闭区间上趋近常数 $G$ 的方式是一致收敛。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　若 $g-f\le0$，证明罚解实际上已等于原解与无约束 Poisson 解。反过来，若无约束解已经可行，罚项是否仍会改变解？可用区间 $(0,1)$、$f=0$、$\psi=-x^2(1-x)^2$ 说明，即使此时 $M$ 也可能不为零。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　同一障碍与载荷下，设 $0<\epsilon_1<\epsilon_2$。用两个罚方程和 $(u_{\epsilon_2}-u_{\epsilon_1})_+$ 证明 $u_{\epsilon_2}\le u_{\epsilon_1}$，即罚得更重并不会使膜压得更低。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　用两条弱方程说明 $\lambda_\epsilon$ 到 $\lambda$ 的 $H^{-1}$ 误差怎样由（7.3）控制（对偶范数以梯度范数为准）。再用一个函数列反例说明，单凭 $H^{-1}$ 收敛不能推出 $L^2$ 收敛。反例不必满足罚问题。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　固定障碍和 $\epsilon$，令 $u_{\epsilon,1},u_{\epsilon,2}$ 对应载荷 $f_1,f_2$。证明
$$
\|\nabla(u_{\epsilon,1}-u_{\epsilon,2})\|_2\le C_P\|f_1-f_2\|_2 ,
$$
并说明为什么这个常数不因罚得更重而变差。

</div>
