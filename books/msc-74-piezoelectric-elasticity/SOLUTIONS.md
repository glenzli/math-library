# 习题解答

## 第一章　标量电焓与两种切线刚度

<div data-mb-solution="piezo-enthalpy-and-energy-values-proof" data-mb-for="piezo-enthalpy-and-energy-values">

**练习 1.1 解。** 代入本构式，$T=3/2-2=-1/2$、$D=2(1/2)+2=3$。电焓为
$$
\mathcal H=\tfrac12\cdot3\cdot(1/2)^2-2(1/2)(1)-\tfrac12\cdot2\cdot1^2
=\tfrac38-1-1=-\tfrac{13}8 .
$$
内能公式给 $U=3/8+(3-1)^2/4=11/8$。用变换关系也得 $\mathcal H+ED=-13/8+3=11/8$。

</div>

<div data-mb-solution="piezo-energy-conjugate-derivatives-proof" data-mb-for="piezo-energy-conjugate-derivatives">

**练习 1.2 解。** 此时 $U(\varepsilon,D)=\varepsilon^2+(D+2\varepsilon)^2/8$，故 $U(1,1)=1+9/8=17/8$。偏导为 $\partial_DU=(D+2\varepsilon)/4$ 和 $\partial_\varepsilon U=2\varepsilon+(D+2\varepsilon)/2$，代入数据给 $E=3/4,T=7/2$。重新计算 $D=e\varepsilon+\kappa E=-2+4(3/4)=1$，$T=c\varepsilon-eE=2+2(3/4)=7/2$，两种结果相同。

</div>

<div data-mb-solution="piezo-positive-definite-necessity-proof" data-mb-for="piezo-positive-definite-necessity">

**练习 1.3 解。** 取 $\varepsilon=0,D\ne0$，$U=D^2/(2\kappa)$ 必须正，所以 $\kappa>0$。取 $D=e\varepsilon,\varepsilon\ne0$，第二个平方项消失，$U=c\varepsilon^2/2$ 必须正，所以 $c>0$。反例中 $c^D=-1+4=3>0$，但在 $\varepsilon=1,D=2$ 时 $U=-1/2$。因此检验固定一个变量时的斜率不足以检验二变量内能的正定性。

</div>

<div data-mb-solution="piezo-stiffness-sign-identification-proof" data-mb-for="piezo-stiffness-sign-identification">

**练习 1.4 解。** 刚度差为 $c^D-c^E=2=e^2/\kappa$，代入 $\kappa=2$ 得 $e^2=4$，所以 $e$ 可为 $2$ 或 $-2$。在 $E=0,\varepsilon=1$ 时有 $D=e$，额外数据 $D=-2$ 指定了 $e=-2$。

</div>

<div data-mb-solution="piezo-fixed-displacement-field-offset-proof" data-mb-for="piezo-fixed-displacement-field-offset">

**练习 1.5 解。** 固定 $D=2$ 时，由 $2=\varepsilon+2E$ 得 $E=1-\varepsilon/2$，所以 $T=2\varepsilon-E=(5/2)\varepsilon-1$。固定 $E=0$ 时 $T=2\varepsilon$。前者斜率为 $5/2$、截距为 $-1$，后者斜率为 $2$、截距为零。固定且非零的 $D$ 同时改变了截距。

</div>

## 第二章　双层平衡与混合边值消元

<div data-mb-solution="piezo-two-layer-uncoupled-baseline-proof" data-mb-for="piezo-two-layer-uncoupled-baseline">

**练习 2.1 解。** 由于 $e_i=0$，有 $\alpha_i=1/c_i,\gamma_i=1/\kappa_i$ 且 $\beta_i=0$。故 $\mathcal A=1+2/2=2$、$\mathcal C=1/3+2=7/3$、$\mathcal B=0$。由端点数据求 $T=4/2=2$、$D=7/(7/3)=3$。两层应变分别为 $T/c_i=2,1$，电场为 $D/\kappa_i=1,3$。因此 $\Delta u=1\cdot2+2\cdot1=4$，$V=1\cdot1+2\cdot3=7$。

</div>

<div data-mb-solution="piezo-two-layer-double-dirichlet-elimination-proof" data-mb-for="piezo-two-layer-double-dirichlet-elimination">

**练习 2.2 解。** 对给定的两层，$\mathcal A=4/3,\mathcal B=1/3,\mathcal C=7/6$，行列式为 $5/3$。代入 $\Delta u=3,V=1/2$，有
$$
T=\frac{(7/6)3-(1/3)(1/2)}{5/3}=2,\qquad
D=\frac{(1/3)3+(4/3)(1/2)}{5/3}=1 .
$$
层内求逆给 $\varepsilon_1=(2+1)/3=1$、$E_1=(-2+2)/3=0$。第二层无耦合，故 $\varepsilon_2=2$、$E_2=1/2$。

</div>

<div data-mb-solution="piezo-two-layer-effective-stiffness-gap-proof" data-mb-for="piezo-two-layer-effective-stiffness-gap">

**练习 2.3 解。** 固定 $D$ 的刚度为 $1/(4/3)=3/4$。固定 $V$ 的刚度为 $(7/6)/(5/3)=7/10$。差值为 $3/4-7/10=1/20>0$。由于模型线性且给定 $V=0$，样本上的比值 $T/\Delta u$ 正是切线刚度。第 2.2 节给 $T/\Delta u=3/(30/7)=7/10$，与消元结果一致。

</div>

<div data-mb-solution="piezo-two-layer-reconstruct-continuous-fields-proof" data-mb-for="piezo-two-layer-reconstruct-continuous-fields">

**练习 2.4 解。** 第 1 层给 $\varepsilon_1=(0+3)/3=1,E_1=(0+6)/3=2$。第 2 层给 $\varepsilon_2=0,E_2=3/2$。由 $u'=\varepsilon,\varphi'=-E$，并在界面连续，
$$
u(x)=
\begin{cases}
x,&0\le x\le1,\\
1,&1\le x\le2,
\end{cases}
\qquad
\varphi(x)=
\begin{cases}
-2x,&0\le x\le1,\\
-2-\tfrac32(x-1),&1\le x\le2.
\end{cases}
$$
因此 $\Delta u=u(2)-u(0)=1$，$V=\varphi(0)-\varphi(2)=7/2$。它们也等于 $\mathcal B D$ 与 $\mathcal C D$。

</div>

<div data-mb-solution="piezo-two-layer-energy-from-layer-sums-proof" data-mb-for="piezo-two-layer-energy-from-layer-sums">

**练习 2.5 解。** 此时 $\varepsilon_1=1,\varepsilon_2=2$，且 $D=1$。第一层的内能为 $2(1)^2/2+(1-1)^2/2=1$，第二层为 $(2)^2/2+1^2/4=9/4$。两层长度都是一，所以总内能为 $13/4$。再用整体公式得到
$$
\tfrac12\left((4/3)\cdot 2^2+(7/6)\cdot1^2\right)
=\tfrac12\cdot\tfrac{13}2=\tfrac{13}4 .
$$

</div>

## 第三章　相反耦合系数与层内电场

<div data-mb-solution="piezo-opposite-signs-zero-net-strain-proof" data-mb-for="piezo-opposite-signs-zero-net-strain">

**练习 3.1 解。** $\mathcal B=0$、$\mathcal C=4/3$，由 $V=\mathcal C D$ 得 $D=3$。对 $T=0$，有 $\varepsilon_i=\beta_iD$、$E_i=\gamma_iD$，故 $\varepsilon_1=1,\varepsilon_2=-1$，而 $E_1=E_2=2$。第一层的位移增量为一，$u(1)=1$。第二层的位移增量为负一，所以 $\Delta u=0$，尽管两层应变均非零。

</div>

<div data-mb-solution="piezo-opposite-signs-unequal-lengths-proof" data-mb-for="piezo-opposite-signs-unequal-lengths">

**练习 3.2 解。** 此时 $\mathcal A=1,\mathcal B=1/3,\mathcal C=2$，故 $D=(V+\mathcal B T)/\mathcal C=1/2$。第一层电场为 $-3/3+(2/3)(1/2)=-2/3$，第二层为 $3/3+(2/3)(1/2)=4/3$。两段电势降的和是 $2(-2/3)+1(4/3)=0$。位移差是 $\mathcal A T+\mathcal B D=3+1/6=19/6$。

</div>

<div data-mb-solution="piezo-weighted-cancellation-mismatched-layers-proof" data-mb-for="piezo-weighted-cancellation-mismatched-layers">

**练习 3.3 解。** $P_1=2+1=3$、$P_2=5+1=6$，所以 $\mathcal B=1/3+2(-1/6)=0$。又有 $\mathcal A=1/3+2/6=2/3$。在 $T=6,D=0$ 时，$E_1=-(1/3)6=-2$、$E_2=-(-1/6)6=1$。故 $V=(-2)+2\cdot1=0$，$\Delta u=(2/3)6=4$。此例的长度与刚度都不相同，加权后的耦合量仍恰好抵消。

</div>

<div data-mb-solution="piezo-terminal-equivalent-internal-potential-proof" data-mb-for="piezo-terminal-equivalent-internal-potential">

**练习 3.4 解。** 双层中 $T=3,D=0$，第一层有 $E=-1$，故 $\varphi(1)=-\int_0^1E\,dx=1$。均匀替代模型的电场为零，所以 $\varphi(1)=0$。两模型都给总内能 $\tfrac12(T\Delta u+DV)=3$。端点数据和总能量同值，而内部电势不同，明确给出了用端点关系无法重构的量。

</div>

<div data-mb-solution="piezo-one-layer-field-zero-boundary-voltage-proof" data-mb-for="piezo-one-layer-field-zero-boundary-voltage">

**练习 3.5 解。** 在 $T=3$ 时有 $E_1=-1+(2/3)D$、$E_2=1+(2/3)D$，且 $V=(4/3)D$。要使 $E_1=0$ 需 $D=3/2$，即 $V=2$。要使 $E_2=0$ 需 $D=-3/2$，即 $V=-2$。无论 $D$ 如何，$E_2-E_1=2$，所以在这个应力条件下没有一个端电压能让两层同时零场。

</div>
