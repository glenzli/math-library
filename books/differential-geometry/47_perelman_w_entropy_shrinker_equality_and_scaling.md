# 第四十七章　Perelman 的 W 熵、尺度不变性与收缩孤子

上一章的加权曲率泛函具有稳态孤子的等号条件，但不具有度量缩放不变性。本章引入剩余时间参数及相应的质量归一化，定义 Perelman 的 $\mathcal W$ 泛函，并证明其尺度不变性、单调平方公式及梯度收缩孤子等号条件。

## 47.1　尺度归一化的 W 泛函

仍设 $M^n$ 为连通闭光滑黎曼流形，$n\ge1$，$\tau>0$，现在取密度

$$
 dm=(4\pi\tau)^{-n/2}e^{-f}dV_g,\qquad \int_M dm=1 .
 \tag{47.1}
$$

参数 $\tau$ 按长度平方的量纲进行缩放。定义能量项与熵项的组合

$$
 \mathcal W(g,f,\tau)=
   \int_M\bigl[\tau(R+|\nabla f|^2)+f-n\bigr]dm .
 \tag{47.2}
$$

与前一章不同，归一化所需的势函数常数同时依赖度量体积及 $\tau$；其时间导数通常不为零。

这一泛函有两种精确不变性。若同时以微分同胚拉回 $g,f$，换元使 $\mathcal W$ 不变。若对常数 $c>0$ 将 $g$ 变为 $cg$、$\tau$ 变为 $c\tau$ 而保持 $f$，则体积乘 $c^{n/2}$，归一化因子乘 $c^{-n/2}$，相互抵消；同时 $R$ 和梯度范数平方乘 $1/c$，所以

$$
 \boxed{\mathcal W(cg,f,c\tau)=\mathcal W(g,f,\tau).}
 \tag{47.3}
$$

由于质量归一条件在该变化下亦保持，式 (47.3) 两侧使用相同的归一化函数数据。若只改变度量并保持 $\tau$ 不变，则不能由此推出不变性。

## 47.2　共轭热密度的归一化演化

现设 $g(t)$ 在所考虑的紧时间段上光滑满足 Ricci 流，$\tau'(t)=-1$ 且 $\tau(t)>0$。令
$u=(4\pi\tau)^{-n/2}e^{-f}$，要求它满足上一章的共轭热方程 $\partial_tu=-\Delta u+Ru$。对其取时间对数导数，得 $\partial_t\log u=-\frac{n\tau'}{2\tau}-\partial_tf$，再利用 $\Delta u/u=|\nabla f|^2-\Delta f$ 及 $\tau'=-1$ 可得

$$
 \partial_tf=-\Delta f+|\nabla f|^2-R+\frac n{2\tau}.
 \tag{47.4}
$$

其中常数项 $n/(2\tau)$ 来自时间归一化因子的导数，而非空间热算子。由共轭热方程知 $\int dm$ 在时间演化中保持不变。

再次采用随时间向量场 $-\nabla_{g(t)}f$ 生成的微分同胚拉回。由第46章的闭流形流存在论证，这些微分同胚在所考虑紧时间段上有定义。记 $A=\operatorname{Ric}+\nabla^2 f$，在拉回坐标中的瞬时速度为

$$
 h=-2A,\qquad \phi=-\operatorname{tr}A+\frac n{2\tau}.
 \tag{47.5}
$$

加入新的归一化常数后，测度变分为

$$
 \partial_t dm=\left(\tfrac12\operatorname{tr}h-\phi
                         -\frac{n\tau'}{2\tau}\right)dm=0.
 \tag{47.6}
$$

因此在上述拉回坐标下，整个归一化热密度保持逐点固定，而并非仅 $e^{-f}dV_g$ 固定。

## 47.3　W 泛函单调公式与收缩孤子等号

**定理 47.1（Perelman 的 $\mathcal W$ 单调公式）。** 对上述满足 Ricci 流、$\tau'=-1$ 和 (47.4) 的光滑数据，

$$
 \boxed{\frac d{dt}\mathcal W(g(t),f(t),\tau(t))
 =2\tau\int_M\left|\operatorname{Ric}+\nabla^2 f-\frac{g}{2\tau}\right|^2dm
 \ge0 .}
 \tag{47.7}
$$

**证明。** 在固定测度的坐标中记 $E=\int_M(R+|\nabla f|^2)dm$。将上一章的第一变分公式用于 $E$ 需注意 $\tau$ 的归一因子也在变。可以等价地引入

$$
 \widetilde f=f+\tfrac n2\log(4\pi\tau).
$$

该函数的空间梯度和 Hessian 与 $f$ 相同，$dm=e^{-\widetilde f}dV_g$。由 (47.5) 和 $\tau'=-1$，有 $\partial_t\widetilde f=-\operatorname{tr}A=\operatorname{tr}h/2$。因此 $E$ 正是上一章的 $\mathcal F(g,\widetilde f)$，可由 (46.6) 得

$$
 E'=2\int_M |A|^2dm .
 \tag{47.8}
$$

由于没有边界，将 $\int_M\Delta f\,e^{-f}dV_g$ 分部积分，并乘在空间为常数的 $(4\pi\tau)^{-n/2}$，给 $\int\Delta f\,dm=\int|\nabla f|^2dm$。故 $\int\operatorname{tr}A\,dm=E$。再由 (47.5)–(47.6) 得

$$
 \frac d{dt}\int_M f\,dm=-E+\frac n{2\tau}.
$$

将 $\mathcal W=\tau E+\int f\,dm-n$ 求导，

$$
 \mathcal W'=-2E+2\tau\int_M|A|^2dm+\frac n{2\tau}.
$$

另一方面，$|g|^2=n$，$\langle A,g\rangle=\operatorname{tr}A$，故

$$
 \begin{aligned}
 2\tau\int_M|A-g/(2\tau)|^2dm
 &=2\tau\int_M|A|^2dm
    -2\int_M\operatorname{tr}A\,dm+\frac n{2\tau}\int_M dm\\
 &=2\tau\int_M|A|^2dm-2E+\frac n{2\tau}.
 \end{aligned}
$$

这与刚才的导数相同。最后由于泛函及右端均在微分同胚同时拉回下不变，换回原坐标仍成立。证毕。

由于 $\tau>0$，且光滑密度处处为正，给定时刻的导数为零当且仅当

$$
 \operatorname{Ric}+\nabla^2 f=\frac1{2\tau}g .
 \tag{47.9}
$$

这正是第四十四章的梯度收缩型 Ricci 孤子方程，其常数为 $\lambda=1/(2\tau)>0$。此处给出瞬时等号条件；熵在整个时间区间恒定要求 (47.9) 在各时刻均成立，不能仅检验单个时刻。

## 47.4　Einstein 缩放解的熵演化

设初始 Einstein 度量 $g_0$ 满足 $\operatorname{Ric}_{g_0}=\kappa g_0$，体积为 $V_0>0$。以下明确采用其整体常数缩放的显式 Ricci 流解。在 $c=1-2\kappa t>0$ 时取 $g(t)=c(t)g_0$，则

$$
 R(t)=n\kappa/c(t),\qquad V(t)=c(t)^{n/2}V_0.
$$

取空间常函数 $f(t)=\log V(t)-\frac n2\log(4\pi\tau(t))$，质量恰归一。它的导数为 $f'=-R+n/(2\tau)$，所以满足 (47.4)。从 (47.2) 直接得到

$$
 \mathcal W(t)=\frac{n\kappa\tau(t)}{c(t)}
             +\log V_0+\frac n2\log\left(\frac{c(t)}{4\pi\tau(t)}\right)-n .
 \tag{47.10}
$$

令 $q=\tau/c$，由 $\tau'=-1$ 与 $c'=-2\kappa$ 得 $q'=(2\kappa q-1)/c$。将 (47.10) 写为
$n\kappa q+\log V_0-\frac n2\log(4\pi q)-n$ 后求导，

$$
 \mathcal W'(t)=\frac n{2\tau(t)}(2\kappa q(t)-1)^2 .
 \tag{47.11}
$$

它恰等于 (47.7) 的 $2\tau n(\kappa/c-1/(2\tau))^2$。若 $\kappa>0$ 并取 $\tau(t)=1/(2\kappa)-t=c(t)/(2\kappa)$，则 $q$ 恒定且 $\mathcal W$ 恒定，说明尺度归一确实消去了纯粹 Einstein 收缩。若 $\kappa\le0$，则在此常密度模型上 $\mathcal W'$ 严格为正，稳态 Einstein 情形也不例外；$\mathcal F$ 的等号与 $\mathcal W$ 的等号不是一回事。

上述恒等式给出与 (47.9) 等价的等号条件，无须预先使用闭流形上收缩孤子的分类结论，也不能由该恒等式推出所有收缩孤子都是 Einstein 度量。

![正 Einstein 缩放解的无量纲尺度熵差](figures/47_einstein_entropy_scale_gap.svg)

在 $\kappa>0$ 的整体缩放模型中，令 $x=2\kappa q=2\kappa\tau/c$，并记匹配尺度 $x=1$ 时的熵值为 $\mathcal W_*$。由 (47.10) 有 $\frac2n(\mathcal W-\mathcal W_*)=x-1-\log x$，其唯一最小值位于 $x=1$。又 $x'=(2\kappa/c)(x-1)$，故只要 $x\ne1$，流在此尺度变量上向远离平衡点的方向演化；匹配剩余收缩时间时才保持该熵值不变。

## 47.5　尺度熵下确界与单调性

定义给定尺度的熵下确界

$$
 \mu(g,\tau)=\inf_{\int dm=1}\mathcal W(g,f,\tau),
 \tag{47.12}
$$

其中在光滑实函数 $f$ 上取下确界。这里可先允许下确界为扩展实数，单调性与尺度不变性无需预先证明一般极小函数的强正性或存在性。确实每一个常函数归一测试给有限的上界；若要证明实数下界，还可使用紧流形的对数 Sobolev 不等式。本节不额外依赖它。

**推论 47.2（尺度熵下确界的单调性）。** 当 $g(t)$ 沿光滑 Ricci 流且 $\tau'=-1$、$\tau>0$ 时，$\mu(g(t),\tau(t))$ 非减；且 $\mu(cg,c\tau)=\mu(g,\tau)$ 对 $c>0$ 成立。

**证明。** 任取晚端 $t_2$ 的归一光滑 $f_2$，得到正终端密度 $u_2=(4\pi\tau(t_2))^{-n/2}e^{-f_2}$，按共轭热方程反向延拓得到早端 $t_1$ 的归一函数 $f_1$。于是

$$
 \mu(g(t_1),\tau(t_1))
 \le\mathcal W(g(t_1),f_1,\tau(t_1))
 \le\mathcal W(g(t_2),f_2,\tau(t_2)).
$$

对晚端所有 $f_2$ 取下确界即得；若晚端下确界为 $-\infty$，则不等式亦迫使早端下确界为 $-\infty$，故扩展实数意义下结论仍成立。尺度变化保留了同一函数 $f$ 对质量归一的要求，因此 (47.3) 逐点成立后取下确界也不变。证毕。

证明中的时间方向由共轭热方程决定：须从晚端指定数据并反向求解，而不能从早端的任意极小密度正向演化后直接断言其为晚端的极小密度。

若 $t_1<t_2$ 且晚端存在由归一光滑势函数给出的严格正极小密度，并且两端下确界均为有限实数且相等，则上述两级不等式均取等。由 (47.7) 的非负积分公式可推出，该密度反向延拓所得的数据在整个时间区间满足收缩孤子方程。该等号推论要求额外的极小解存在性及有限性条件，单调性本身则不依赖这些条件。

## 习题

<div data-mb-exercise="ch47-ex01">

**练习 47.1。** 若 $g$ 固定，$\tau$ 从某个正值乘以 $b>0$，问为使 (47.1) 的密度不变，$f$ 应增加什么常数；核对归一化符号。

</div>

<div data-mb-exercise="ch47-ex02">

**练习 47.2。** 已知平直闭环面上 Ricci 流不变，体积为 $V$，取空间常值归一 $f$，求 $\mathcal W$、其导数，并核对与平方公式相同。

</div>

<div data-mb-exercise="ch47-ex03">

**练习 47.3。** 对二维单位圆球的收缩 Ricci 流取 $\tau=1/2-t>0$，取空间常值归一化 $f$，求 $\mathcal W$ 的精确常值。

</div>

<div data-mb-exercise="ch47-ex04">

**练习 47.4。** 证明任意满足共轭热演化的单位质量密度都有

$$
 \mathcal W'\ge\frac{2\tau}{n}\bigl(E-n/(2\tau)\bigr)^2
$$

其中 $E=\int(R+|\nabla f|^2)dm$。说明该估计为什么比单调性强，并说明取等的张量条件及迹条件。

</div>

<div data-mb-exercise="ch47-ex05">

**练习 47.5。** 设给定光滑闭流形的 $g,\tau$，并写 $u=w^2=(4\pi\tau)^{-n/2}e^{-f}$（$w>0$、$\int w^2dV_g=1$）。把 (47.2) 完全改写为 $w$ 的泛函，并对该形式计算单位质量约束下的欧拉–拉格朗日方程。

</div>

[查看本章题解](SOLUTIONS.md#第四十七章)
