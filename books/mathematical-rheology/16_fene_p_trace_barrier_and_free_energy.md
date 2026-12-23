# 第十六章　伸长有上限时，构象为何既不塌陷也不越界

[第十五章](15_oldroyd_b_shear_and_planar_extension_threshold.md)的理想弹簧在持续拉伸中可能没有稳态：拉伸不断输入，线性松弛追不上。但真实分子链并不能无界伸长。一种模型是在构象总伸长接近上限时把松弛加得很强。因此出现两个不同的数学边界：构象的某个特征值不能降到零，特征值总和也不能达到上限。

本章只考察沿一条给定物质轨迹的矩阵常微分方程。我们用合同变换保住正定性，再用迹方程挡住另一个边界；最后核对输入功与储能的精确关系。它不是含速度方程的流体偏微分方程全局存在性结论。

## 16.1 用迹改变松弛，但不改变坐标规则

取矩阵阶数 $d\ge2$、伸长上界 $b>d$、松弛时间 $\tau>0$、聚合物黏度系数 $\eta_{\mathrm p}>0$。令
$$
f_b(r)=\frac{b-d}{b-r},\qquad
\mathcal A_b=\{A=A^T>0:\ \operatorname{tr}A<b\}.
$$
给定沿轨迹连续的速度梯度 $L(t)$，取 $D=(L+L^T)/2$。归一到 $A=I$ 为无变形平衡的 FENE-P 构象方程写为
$$
\dot A=LA+AL^T-\frac{f_b(\operatorname{tr}A)A-I}{\tau},
\qquad
\sigma_{\mathrm p}=\frac{\eta_{\mathrm p}}{\tau}\bigl(f_b(\operatorname{tr}A)A-I\bigr).
$$
$f_b(d)=1$，当 $r\uparrow b$ 时 $f_b(r)\to\infty$。不同教材可把参数吸收到构象或有限伸长常数里；本章所有公式都使用这个平衡归一化。关于含迹势和行列式势的同类模型，可参照 [Barrett 与 Boyaval 的分析](https://arxiv.org/abs/1704.00886)。

换观察者时沿用[第十四章](14_oldroyd_b_objectivity_positive_conformation_and_energy.md)的 $A'=QAQ^T$ 与 $L'=QLQ^T+\dot Q Q^T$。迹在正交合同下不变，所以乘子 $f_b$ 不变，构象方程和应力仍按同样规则变换。有限伸长依赖系综的总伸长而不依赖某一坐标轴。

## 16.2 有限时间内两个边界都到不了

**定理 16.1（正定与迹屏障）。** 若 $L$ 在每个有限时间区间连续，$A(0)\in\mathcal A_b$，则矩阵方程有唯一的全时间正向解，并始终留在 $\mathcal A_b$。对每个有限 $T$，存在 $\delta>0$，使 $0\le t\le T$ 时 $\operatorname{tr}A(t)\le b-\delta$；最小特征值也有一个依赖 $T$ 与初值的正下界。

**证明。** 右端在域内关于矩阵变量局部 Lipschitz，因此有唯一的局部解。先在该解还在域内的时间上工作，令 $r=\operatorname{tr}A$、$B=\max_{[0,T]}\|L(t)\|_{\mathrm{op}}$。由于 $A$ 正定且 $\|D\|_{\mathrm{op}}\le B$，
$$
r'=2\,\operatorname{tr}(DA)-\frac{f_b(r)r-d}{\tau}
\le 2Br+\frac d\tau-\frac{f_b(r)r}{\tau}.
$$
右端在 $r\uparrow b$ 时趋于负无穷。选 $r_*<b$ 且 $r_*>r(0)$，使右端在 $r_*$ 为负。若轨迹从下方第一次碰到 $r_*$，其导数应不负，矛盾。故该区间内 $r\le r_*$，特别是 $f_b(r)$ 有统一上界 $F_*$。

令 $U(t,s)$ 为 $\partial_t U=L(t)U$、$U(s,s)=I$ 的基本解。沿已经存在的解，记 $\varphi(t)=f_b(r(t))$，将其当作给定连续标量系数，求解线性矩阵方程得
$$
A(t)=e^{-\tau^{-1}\int_0^t\varphi(v)dv}U(t,0)A(0)U(t,0)^T
+\frac1\tau\int_0^t e^{-\tau^{-1}\int_s^t\varphi(v)dv}
            U(t,s)U(t,s)^T\,ds .
$$
对右端直接求导可核对公式。积分项半正定，第一项正定。由基本解的逆满足 $\|U(t,0)^{-1}\|_{\mathrm{op}}\le e^{BT}$，第一项的最小特征值至少 $e^{-(2B+F_*/\tau)T}\lambda_{\min}(A(0))$。所以既无迹越界也无特征值归零，而迹的上界同时给出矩阵范数上界。解在任意可能的有限终点前都留在域内的紧集，局部常微分方程延拓排除该终点。

这个证明用不同机制办两件事：迹方程不提供单个小特征值的下界；反过来，只知道正定也不能保住迹上限。

## 16.3 自由能同时看见两条危险边界

令
$$
\psi(A)=\frac12\left[-(b-d)\log\frac{b-\operatorname{tr}A}{b-d}-\log\det A\right].
$$
可将 $\Psi(A)=(\eta_{\mathrm p}/\tau)\psi(A)$ 看作体积自由能。第一项在迹趋近 $b$ 时发散，第二项在特征值趋零、其余各项受迹界控制时发散。两个势分别对应刚才的两条边界。

**定理 16.2（输入功与松弛耗散）。** $\psi$ 在 $\mathcal A_b$ 非负，且只在 $I$ 取零。沿解有
$$
\frac d{dt}\Psi(A)=\sigma_{\mathrm p}:D
-\frac{\eta_{\mathrm p}}{2\tau^2}\operatorname{tr}
   \big[A^{-1}\big(f_b(\operatorname{tr}A)A-I\big)^2\big].
$$
耗散项非负，且恰在 $I$ 为零。无变形输入 $L=0$ 时，解趋于 $I$，并在每个固定自由能次水平集内具有指数下降界。

**证明。** 写 $f=f_b(\operatorname{tr}A)$。微分迹与行列式得 $\nabla\psi(A)=(fI-A^{-1})/2$。在对称方向 $H$ 上二阶导数为
$$
\frac12 f_b'(\operatorname{tr}A)(\operatorname{tr}H)^2+
\frac12\operatorname{tr}(A^{-1}HA^{-1}H)>0
$$
对 $H\ne0$ 成立，因为第二项是 $A^{-1/2}HA^{-1/2}$ 的 Frobenius 范数平方的一半。域 $\mathcal A_b$ 凸且在 $I$ 处梯度为零、函数值为零，故最低点恰为 $I$。将 $\dot A$ 代入 $\nabla\psi:\dot A$：由迹循环与对称性，对流部分为 $(fA-I):D$；松弛部分为 $-(2\tau)^{-1}\operatorname{tr}[A^{-1}(fA-I)^2]$。乘 $\eta_{\mathrm p}/\tau$ 即得能量式。耗散是各特征值 $a_i>0$ 上的 $(fa_i-1)^2/a_i$ 之和；若全为零，$A=I/f$。把迹 $d/f$ 代入 $f=(b-d)/(b-d/f)$，得 $f=1$，所以仅 $A=I$。

最后设 $L=0$。耗散使 $\psi$ 不增，其初始次水平集在域内紧：迹势的下界是有限数，$\det A$ 又有统一上界，所以两条发散边界不能靠另一项的负值抵消。于是该次水平集中有统一正下界 $a_*$ 控制最小特征值。对全域，$\lambda_{\max}(A)<b$ 使上述 Hessian 不小于 $m\|H\|_{\mathrm F}^2$，其中 $m=1/(2b^2)$；例如在 $A$ 的正交特征基中，每个平方矩阵元的权重 $1/(a_i a_j)$ 至少 $1/b^2$。沿 $A$ 到 $I$ 的线段积分二阶导数给
$$
\frac m2\|A-I\|_{\mathrm F}^2\le\psi(A)
\le\frac{\|\nabla\psi(A)\|_{\mathrm F}^2}{2m}.
$$
第二式可从 $0=\psi(I)\ge\psi(A)+\nabla\psi(A):(I-A)+m\|I-A\|^2/2$ 配方得到。松弛时 $-\dot\psi\ge(2a_*/\tau)\|\nabla\psi\|_{\mathrm F}^2\ge(4a_*m/\tau)\psi$。积分得指数下降，并由第一式知 $A\to I$。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1（转动不会触发伸长上界）。** 对时变正交坐标 $Q(t)$，检查 $f_b(\operatorname{tr} A)$ 和 $\sigma_{\mathrm p}:D$ 是否改变。若初态 $I$、$L$ 反对称，是否会产生聚合物应力？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2（纯转动下的迹）。** 若 $L(t)$ 反对称，求 $r=\operatorname{tr}A$ 所满足的封闭标量方程，证明 $r(t)$ 单调趋于 $d$，或初始即为 $d$ 时保持常值。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3（给迹屏障一个可计算的余量）。** 在 $[0,T]$ 上已知 $\|L\|_{\mathrm{op}}\le B$。证明可选
$$
\delta=\min\!\left(\frac{b-d}{2},\frac{b-r(0)}2,\frac{b(b-d)}{4(2\tau B b+d)}\right)
$$
使 $r(t)\le b-\delta$。它是否依赖当前矩阵的最小特征值？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4（无流条件下的各向同性松弛）。** 若 $L=0$、$A(0)=(r_0/d)I$、$0<r_0<b$ 且 $r_0\ne d$，证明构象始终各向同性，给出 $r(t)$ 的隐式时间式及平衡附近的线性松弛率。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5（无限伸长参数极限）。** 固定一个正定矩阵 $A$，令 $b\to\infty$，检查方程、能量和耗散如何回到第十四章的 Oldroyd-B 表式。为什么这个计算还不能推出所有靠近 $b$ 的构象都有同样极限？

</div>
