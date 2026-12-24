# 第四十七章　引入剩余时间与归一化热密度，为什么收缩孤子成为新的熵等号

上一章的曲率能量能检测稳态孤子，但它在度量缩放下并不不变。若曲率流的自然尺度正在向零收缩，只看未归一化能量会把纯粹尺度变化也记录为增长。本章采用剩余时间参数构造 Perelman 的 $\mathcal W$ 泛函。它把尺度、热密度与曲率的变化精确配平，最终出现梯度收缩孤子张量的非负平方。

## 47.1 尺度归一的函数和热质量

仍设 $M^n$ 为连通闭光滑黎曼流形，$\tau>0$，现在取密度

$$
 dm=(4\pi\tau)^{-n/2}e^{-f}dV_g,\qquad \int_M dm=1 .
 \tag{47.1}
$$

这个 $\tau$ 具有度量长度平方的尺度。定义能量和熵项组合

$$
 \mathcal W(g,f,\tau)=
   \int_M\bigl[\tau(R+|\nabla f|^2)+f-n\bigr]dm .
 \tag{47.2}
$$

和前一章不同，质量归一中的常函数平移不仅依赖体积，也依赖 $\tau$；不能将它的时间导数当作零。

这一泛函有两种精确不变性。若同时以微分同胚拉回 $g,f$，换元使 $\mathcal W$ 不变。若对常数 $c>0$ 将 $g$ 变为 $cg$、$\tau$ 变为 $c\tau$ 而保持 $f$，则体积乘 $c^{n/2}$，归一化因子乘 $c^{-n/2}$，相互抵消；同时 $R$ 和梯度范数平方乘 $1/c$，所以

$$
 \boxed{\mathcal W(cg,f,c\tau)=\mathcal W(g,f,\tau).}
 \tag{47.3}
$$

因归一质量在这种变化下亦保持，式 (47.3) 的两边定义在同一份质量归一的函数数据上。它没有声称单独改变度量而夹住 $\tau$ 就具有不变性。

## 47.2 共轭热演化中的正确常数项

现设 $g(t)$ 光滑满足 Ricci 流，$\tau'(t)=-1$ 且 $\tau(t)>0$。令
$u=(4\pi\tau)^{-n/2}e^{-f}$，要求它满足上一章的共轭热方程 $\partial_tu=-\Delta u+Ru$。对其取对数可得

$$
 \partial_tf=-\Delta f+|\nabla f|^2-R+\frac n{2\tau}.
 \tag{47.4}
$$

这里的 $n/(2\tau)$ 来自时间因子本身，而不是来自空间热算子的变化。共轭热方程已经说明 $\int dm$ 沿时间保持归一。

再次采用向量场 $-\nabla f$ 生成的坐标变换。记 $A=\operatorname{Ric}+\nabla^2 f$，在拉回坐标中的瞬时速度为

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

所以沿这个坐标变化，整个归一热密度而不是仅 $e^{-f}dV_g$ 在各点固定。

## 47.3 单调平方公式与收缩孤子等号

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

由于没有边界，分部积分给 $\int\Delta f\,dm=\int|\nabla f|^2dm$。故 $\int\operatorname{tr}A\,dm=E$。再由 (47.5)–(47.6) 得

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

因 $\tau>0$，且平滑正密度处处正，给定时刻导数为零恰当

$$
 \operatorname{Ric}+\nabla^2 f=\frac1{2\tau}g .
 \tag{47.9}
$$

这与第四十四章的梯度收缩型 Ricci 孤子方程完全一致，常数 $\lambda=1/(2\tau)>0$。注意这是瞬时等号条件；若要求整个时间区间内熵恒定，必须让每个时刻都满足 (47.9)，而不是只有一个瞬时满足。

## 47.4 正 Einstein 度量的纯缩放怎样取得等号

设初始 Einstein 度量 $g_0$ 满足 $\operatorname{Ric}_{g_0}=\kappa g_0$，体积为 $V_0$。在 $c=1-2\kappa t>0$ 时取 $g(t)=c(t)g_0$，则

$$
 R(t)=n\kappa/c(t),\qquad V(t)=c(t)^{n/2}V_0.
$$

取空间常函数 $f(t)=\log V(t)-\frac n2\log(4\pi\tau(t))$，质量恰归一。它的导数为 $f'=-R+n/(2\tau)$，所以满足 (47.4)。从 (47.2) 直接得到

$$
 \mathcal W(t)=\frac{n\kappa\tau(t)}{c(t)}
             +\log V_0+\frac n2\log\left(\frac{c(t)}{4\pi\tau(t)}\right)-n .
 \tag{47.10}
$$

令 $q=\tau/c$，则 $q'=(2\kappa q-1)/c$。将 (47.10) 写为
$n\kappa q+\log V_0-\frac n2\log(4\pi q)-n$ 后求导，

$$
 \mathcal W'(t)=\frac n{2\tau(t)}(2\kappa q(t)-1)^2 .
 \tag{47.11}
$$

它恰等于 (47.7) 的 $2\tau n(\kappa/c-1/(2\tau))^2$。若 $\kappa>0$ 并取 $\tau(t)=1/(2\kappa)-t=c(t)/(2\kappa)$，则 $q$ 恒定且 $\mathcal W$ 恒定，说明尺度归一确实消去了纯粹 Einstein 收缩。若 $\kappa\le0$，则在此常密度模型上 $\mathcal W'$ 严格为正，稳态 Einstein 情形也不例外；$\mathcal F$ 的等号与 $\mathcal W$ 的等号不是一回事。

这里不必使用闭流形上一般收缩孤子的分类；恒等式只能说明等号对应 (47.9)，并不自动说明所有收缩孤子均为 Einstein 度量。

## 47.5 在热密度上取下确界

定义给定尺度的熵下确界

$$
 \mu(g,\tau)=\inf_{\int dm=1}\mathcal W(g,f,\tau),
 \tag{47.12}
$$

其中在光滑实函数 $f$ 上取下确界。这里可先允许下确界为扩展实数，单调性与尺度不变性无需预先证明一般极小函数的强正性或存在性。确实每一个常函数归一测试给有限的上界；若要证明实数下界，还可使用紧流形的对数 Sobolev 不等式。本节不额外依赖它。

**推论 47.2。** 当 $g(t)$ 沿光滑 Ricci 流且 $\tau'=-1$、$\tau>0$ 时，$\mu(g(t),\tau(t))$ 非减；且 $\mu(cg,c\tau)=\mu(g,\tau)$ 对 $c>0$ 成立。

**证明。** 任取晚端 $t_2$ 的归一光滑 $f_2$，得到正终端密度 $u_2=(4\pi\tau(t_2))^{-n/2}e^{-f_2}$，按共轭热方程反向延拓得到早端 $t_1$ 的归一函数 $f_1$。于是

$$
 \mu(g(t_1),\tau(t_1))
 \le\mathcal W(g(t_1),f_1,\tau(t_1))
 \le\mathcal W(g(t_2),f_2,\tau(t_2)).
$$

对晚端所有 $f_2$ 取下确界即得。尺度变化保留了同一函数 $f$ 对质量归一的要求，因此 (47.3) 逐点成立后取下确界也不变。证毕。

这个论证的方向很重要：共轭热方程需从晚端往早端解。不能在早端固定任意极小密度，然后在通常时间方向演化并宣称得到晚端最小值。

若还知道晚端存在光滑正极小密度且两端下确界相等为实数，则上面的两条不等式都必须取等，由 (47.7) 的非负积分可推出在该密度的整个反向延拓区间上满足收缩孤子方程。这一等号推论清楚列出了额外的极小解和有限性条件，而单调性本身不需要它们。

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
