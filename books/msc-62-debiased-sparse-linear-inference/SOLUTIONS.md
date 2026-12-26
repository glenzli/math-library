# 习题解答

## 第一章　Lasso 误差与一步校正

<div data-mb-solution="ds-01-01-answer" data-mb-for="ds-01-01">

**解 1.1。** 令 $w=X^\top Y/n$。因 $G=I_2$，目标除去常数后为 $\sum_i[(b_i-w_i)^2/2+|b_i|]$。在 $b_i>0$ 时导数为 $b_i-w_i+1$，在 $b_i<0$ 时为 $b_i-w_i-1$。前者给 $b_i=w_i-1$（$w_i>1$ 时有效），后者给 $b_i=w_i+1$（$w_i<-1$ 时有效）。若 $|w_i|\le1$，目标在零的左导数非正、右导数非负，最小点为零。

所以本题 $\widehat\beta=(2,0)^\top$，而 $X^\top(Y-X\widehat\beta)/n=w-\widehat\beta=(1,-1/2)^\top$。逐坐标校正得到 $\widetilde\beta=(3,-1/2)^\top$。

</div>

<div data-mb-solution="ds-01-02-answer" data-mb-for="ds-01-02">

**解 1.2。** 对任一 $b$，将目标与零向量的目标作差，

$$
L_Y(b)-L_Y(0)
=\tfrac12 b^\top G b-b^\top X^\top Y/n+\lambda\|b\|_1
\ge \bigl(\lambda-\|X^\top Y/n\|_\infty\bigr)\|b\|_1 .
$$

最后一步用到 $G$ 半正定和逐坐标三角不等式。括号在假设下严格为正，任一非零 $b$ 的目标都严格更大。正差由惩罚产生，所以即使 $G$ 有零空间，这个唯一性也成立。

</div>

<div data-mb-solution="ds-01-03-answer" data-mb-for="ds-01-03">

**解 1.3。** 对 $S=\{1\}$，兼容锥为 $|h_2|\le3|h_1|$。锥中非零点必有 $h_1\ne0$，令 $u=h_2/h_1$，即 $u\in[-3,3]$。因 $s=1$，应比较

$$
\frac{h^\top Gh}{h_1^2}=1+2\rho u+u^2=1-\rho^2+(u+\rho)^2 .
$$

最小点 $u=-\rho$ 在允许区间内，故最大 $\kappa^2$ 为 $1-\rho^2$。当 $|\rho|=1$ 时，它等于零，没有正的兼容下界。当 $\rho=1/2$，有 $Ge_1-e_1=(0,1/2)^\top$，故 $\mu_1=1/2$。余量界为 $4(1/2)\lambda/(3/4)=8\lambda/3$。

</div>

<div data-mb-solution="ds-01-04-answer" data-mb-for="ds-01-04">

**解 1.4。** 对任一 $h$，$h^\top Gh=h_1^2+(h_2+h_3)^2$。若 $S=\{1\}$，这个量至少为 $h_1^2$，所以 $\kappa^2=1$ 满足条件。取 $h=e_1$ 在锥中且取等号，所以一是最大值。

若 $S=\{2\}$，取 $h=(0,1,-1)^\top$，锥内外分量的 $\ell_1$ 范数都为一，符合兼容锥。该向量预测二次型为零，但 $\|h_S\|_1=1$，因此任何正的 $\kappa$ 都不能成立。

</div>

<div data-mb-solution="ds-01-05-answer" data-mb-for="ds-01-05">

**解 1.5。** 有 $X^\top Y/n=G\beta=(0,1/4)^\top$，其无穷范数小于 $\lambda=1/2$。题 1.2 的目标差计算只需要这个数值条件，所以 $\widehat\beta=0$。此时 $\Delta=(0,-1)^\top$。

用 $m=e_2$ 修正得到 $\widetilde\beta_2=1/4$，所以总误差是 $-3/4$。噪声为零，整个误差即余量。直接计算，

$$
(e_2-Ge_2)^\top\Delta=(0,3/4)\cdot(0,-1)=-3/4.
$$

另一方面 $\mu_2=3/4$，$\|\Delta\|_1=1$，故余量绝对值正好等于 $\mu_2\|\Delta\|_1$。

</div>

## 第二章　有限区间和方向限制

<div data-mb-solution="ds-02-01-answer" data-mb-for="ds-02-01">

**解 2.1。** 有 $2p/\delta=8000$、$2\sigma/\sqrt n=2/5$，故 $\lambda=(2/5)\sqrt{2\log8000}$。取 $1-\alpha/2=49/50$，高斯项半径为

$$
z_{49/50}\,\frac15\sqrt{\frac32}.
$$

余量项为 $4(1/50)3\lambda/(1/4)=(24/25)\lambda$。把两项相加为总半径，定理 2.1 给出至少 $1-1/25-1/100=19/20$ 的覆盖。

</div>

<div data-mb-solution="ds-02-02-answer" data-mb-for="ds-02-02">

**解 2.2。** 对 $m=e_1$，有 $v_m=1$、$\mu_1=1/2$。精确方向是 $m=(4/3,-2/3)^\top$，代回可见 $Gm=e_1$，因此 $v_m=m^\top e_1=4/3$、$\mu_1=0$。

令 $a=z_{1-\alpha/2}\sigma/\sqrt n$。近似方向的半径为 $a+8\lambda/3$，精确方向为 $2a/\sqrt3$。若

$$
\frac{8\lambda}3>\left(\frac2{\sqrt3}-1\right)a ,
$$

精确方向的半径较小。反向不等式给近似方向较小，等号时二者相同。精确方向完全消去余量，方差则比近似方向大。

</div>

<div data-mb-solution="ds-02-03-answer" data-mb-for="ds-02-03">

**解 2.3。** 对 $h=(1,-1)^\top$，$Gh=0$ 且 $|h_1|/\|h\|_1=1/2$，所以任何方向的逼近误差至少为 $1/2$。令 $m=(1/2,0)^\top$，则 $Gm=(1/2,1/2)^\top$，达到该下界。

取任意 $a\ne0$，两个系数 $(a,0)^\top$ 与 $(0,a)^\top$ 的差为 $ah$。由 $Gh=0$ 得 $\|Xh\|_2^2/n=h^\top Gh=0$，故二者产生相同观测均值。第一坐标的差异不能由该均值区分。

</div>

<div data-mb-solution="ds-02-04-answer" data-mb-for="ds-02-04">

**解 2.4。** 取 $m=e_1$，则 $Gm=e_1$ 且 $v_m=1$。一步修正可直接化为

$$
\widetilde\beta_1
=\widehat\beta_1+\frac{X_1^\top Y}{n}-(G\widehat\beta)_1
=\frac{X_1^\top Y}{n}.
$$

因第一列与其他列正交且平方长度为 $n$，这个值等于 $\beta_1+X_1^\top\varepsilon/n$。后一个噪声项方差为 $\sigma^2/n$，所以 $\widetilde\beta_1\pm z_{1-\alpha/2}\sigma/\sqrt n$ 是覆盖恰为 $1-\alpha$ 的区间。其他两列可以重复，其系数怎样取都不进入第一列的投影。

</div>

<div data-mb-solution="ds-02-05-answer" data-mb-for="ds-02-05">

**解 2.5。** 对任一列，得分方差至多为 $\sigma^2 L^2/n$。同样的正态尾界给

$$
P(\mathcal E_\lambda^c)
\le2p\exp\!\left(-\frac{n\lambda^2}{8\sigma^2 L^2}\right).
$$

所以可取 $\lambda=(2\sigma L/\sqrt n)\sqrt{2\log(2p/\delta)}$。若只有一列，则它的得分标准差恰为 $\sigma L/\sqrt n$。在 $n,\lambda$ 固定且 $L\to\infty$ 时，

$$
P(\mathcal E_\lambda^c)
=P\!\left(|Z|>\frac{\lambda\sqrt n}{2\sigma L}\right)\longrightarrow1,
\qquad Z\sim N(0,1).
$$

因为标准正态在零点没有概率质量，固定噪声阈值会逐渐失去约束作用。

</div>
