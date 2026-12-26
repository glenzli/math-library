# 习题解答

## 第一章　什么时候逻辑回归没有有限的最大似然估计

<div data-mb-solution="logistic-separation-01-complete-answer" data-mb-for="logistic-separation-01-complete">

**练习 1.1 解。** 取 $v=(-2,1)^{\mathsf T}$，线性变化量依次为 $z_i-2=-2,-1,1,2$，乘上类别符号后为 $2,1,1,2$。全为正，故是完全分离。沿 $\beta=t v$，
$$
\ell(t v)=-2\log(1+e^{-t})-2\log(1+e^{-2t}).
$$
此式随 $t$ 增长趋于 $0$。有限参数的每一项都小于零，所以 $0$ 是整份对数似然的上确界，且取不到。

</div>

<div data-mb-solution="logistic-separation-01-quasi-answer" data-mb-for="logistic-separation-01-quasi">

**练习 1.2 解。** 只增加斜率的方向给出有符号变化量 $(1,0,0,0,1)$，因此具有弱分离。$z=0$ 处有两种标签，完全分离会同时要求截距方向两个相反的符号都严格为正，故只能是准完全分离。

记 $\pi$ 为 $z=0$ 处的拟合概率。这三项的对数似然为 $\log\pi+2\log(1-\pi)$，严格凹且在 $\pi=1/3$ 处最大，达到 $\log(4/27)$。两个端点的对数似然都小于零，故 $\log(4/27)$ 是上界。取截距 $-\log2$、斜率 $t\to+\infty$，三条居中记录保有最大的贡献，对应 $z=-1$ 的失败和 $z=1$ 的成功的概率都趋于 $1$，所得对数似然趋于这个上界。

</div>

<div data-mb-solution="logistic-separation-01-overlap-answer" data-mb-for="logistic-separation-01-overlap">

**练习 1.3 解。** 两组都有成功和失败。对方向 $(u,v)^{\mathsf T}$，$z=-1$ 处的两种标签要求 $u-v=0$，$z=1$ 的两种标签要求 $u+v=0$，故只有零方向满足所有非严格约束。取两个组各自的线性预测为 $\eta_-=\beta_0-\beta_1$、$\eta_+=\beta_0+\beta_1$，这是对参数的可逆变换。对两个组分别最大化伯努利似然，得到 $\widehat\pi_-=1/3$、$\widehat\pi_+=3/4$。于是 $\eta_-=-\log2$、$\eta_+=\log3$，所以
$$
\widehat\beta_0=\tfrac12\log(3/2),\qquad
\widehat\beta_1=\tfrac12\log6.
$$

</div>

<div data-mb-solution="logistic-separation-01-rank-answer" data-mb-for="logistic-separation-01-rank">

**练习 1.4 解。** 这时参数只通过 $s=\beta_0+\beta_1$ 进入似然。方向 $(1,-1)^{\mathsf T}$ 使两条线性预测都保持不变，且非零。给定相同的拟合概率 $\pi$，一条成功一条失败的似然为 $\pi(1-\pi)$，在 $\pi=1/2$ 唯一达到最大。故所有 $\beta_0+\beta_1=0$ 的参数都是最大点。有符号向量是 $(1,1)^{\mathsf T}$ 与其相反向量，它们在任一方向的变化量也互为相反数。如果都非负，就只能都等于零，因而没有定义 1.1 的弱分离方向。此例说明秩不足时，可以有有限的似然最大点和不同的最大化系数。

</div>

<div data-mb-solution="logistic-separation-01-hull-answer" data-mb-for="logistic-separation-01-hull">

**练习 1.5 解。** 若 $0$ 为内点，$K$ 包含一个以 $0$ 为中心、半径正的开球。对任意单位向量 $u$，可取球内一点 $-\varepsilon u$，它与 $u$ 的内积为 $-\varepsilon$。由于它是 $a_i$ 的凸组合，至少一个 $a_i^{\mathsf T}u<0$。由定理 1.3，有有限极大似然。

反过来，若没有弱分离方向，定理 1.3 的证明给出 $\min_i a_i^{\mathsf T}u\le-\delta$，对每个单位向量 $u$ 成立。把 $u$ 换成 $-u$ 便有 $\max_i a_i^{\mathsf T}u\ge\delta$。设 $\|z\|<\delta$ 而 $z\notin K$。因 $K$ 紧，可取 $K$ 中离 $z$ 最近的点 $v$。沿线段 $v+t(a-v)$（$a\in K$）求平方距离在 $t=0$ 的右导数，得 $(z-v)^{\mathsf T}(a-v)\le0$。令 $u=(z-v)/\|z-v\|$，则每个 $a_i^{\mathsf T}u\le v^{\mathsf T}u< z^{\mathsf T}u\le\|z\|<\delta$，矛盾。因此开球 $\|z\|<\delta$ 包含于 $K$。

若有全正权重满足 $\sum_i\lambda_i a_i=0$，任一使所有 $a_i^{\mathsf T}u\ge0$ 的方向只能令它们全为零，否则合计的内积严格为正。于是没有弱分离，按已证方向即得内点。若 $0$ 为内点，令 $\bar a=n^{-1}\sum_i a_i$，取充分小的 $\varepsilon\in(0,1)$ 使 $-\varepsilon\bar a/(1-\varepsilon)\in K$。写该点为 $\sum_i\mu_i a_i$，其中 $\mu_i\ge0$ 且 $\sum_i\mu_i=1$。取 $\lambda_i=\varepsilon/n+(1-\varepsilon)\mu_i>0$，便有 $\sum_i\lambda_i=1$ 且 $\sum_i\lambda_i a_i=0$。

</div>

## 第二章　用信息行列式得到有限估计

<div data-mb-solution="logistic-separation-02-half-count-answer" data-mb-for="logistic-separation-02-half-count">

**练习 2.1 解。** 全部失败时 $s=0$，式（2.4）给出 $1/10$ 和 $-\log9$。一次成功时 $s=1$，得到 $3/10$ 和 $\log(3/7)$。在真实成功概率 $p$ 下，成功次数期望为 $4p$，因此
$$
\mathbb E_p\widehat\pi_{\rm F}=\frac{4p+1/2}{5},
\qquad
\mathbb E_p\widehat\pi_{\rm F}-p=\frac{1/2-p}{5}.
$$
这个概率估计只有在 $p=1/2$ 时无偏。对数胜算参数的偏差是另一个问题。

</div>

<div data-mb-solution="logistic-separation-02-saturated-answer" data-mb-for="logistic-separation-02-saturated">

**练习 2.2 解。** 设 $\pi_A,\pi_B$ 是两组的概率，$w_A=\pi_A(1-\pi_A)$、$w_B=\pi_B(1-\pi_B)$。设计的两种行分别只含一个非零坐标，所以 $I=\operatorname{diag}(2w_A,4w_B)$。其行列式是两个对角元的乘积，惩罚项把两个只含截距的调整目标相加。于是 $\widehat\pi_A=(0+1/2)/(2+1)=1/6$，$\widehat\pi_B=(3+1/2)/(4+1)=7/10$。对应胜算分别为 $1/5$ 和 $7/3$，故 B 对 A 的对数胜算差是 $\log\bigl((7/3)/(1/5)\bigr)=\log(35/3)$。

</div>

<div data-mb-solution="logistic-separation-02-change-basis-answer" data-mb-for="logistic-separation-02-change-basis">

**练习 2.3 解。** 当 $\beta=M\widetilde\beta$ 时，两种表示给同一线性预测，所以 $\ell$ 和 $W$ 相同。新信息矩阵为 $\widetilde I=M^{\mathsf T}IM$，故
$$
\widetilde\ell_{\rm F}(\widetilde\beta)
=\ell_{\rm F}(M\widetilde\beta)+\log|\det M|.
$$
因此新系数的全局最大点集合恰为对原集合应用 $M^{-1}$ 所得的集合。第 $i$ 行的新列向量为 $\widetilde x_i=M^{\mathsf T}x_i$，代入 $\widetilde I^{-1}=M^{-1}I^{-1}(M^{\mathsf T})^{-1}$，得到
$$
w_i\widetilde x_i^{\mathsf T}\widetilde I^{-1}\widetilde x_i
=w_i x_i^{\mathsf T}I^{-1}x_i=h_i.
$$

</div>

<div data-mb-solution="logistic-separation-02-score-answer" data-mb-for="logistic-separation-02-score">

**练习 2.4 解。** 三个概率依次为 $1/3,1/2,2/3$，所以 $w=(2/9,1/4,2/9)$。两端的 $z$ 相反且权重相同，使信息矩阵的非对角元为零，得到 $I=\operatorname{diag}(25/36,4/9)$。在两端有
$$
h_1=h_3=\frac29\left(\frac{36}{25}+\frac94\right)=\frac{41}{50},
\qquad
h_2=\frac14\frac{36}{25}=\frac9{25}.
$$
普通残差 $y_i-\pi_i$ 是 $(-1/3,-1/2,1/3)$。对其直接求和与乘 $z_i$ 后求和，普通得分为 $(-1/2,2/3)^{\mathsf T}$。调整残差 $h_i(1/2-\pi_i)$ 是 $(41/300,0,-41/300)$，给截距的调整为零，给斜率的调整为 $-41/150$，因此（2.3）为 $(-1/2,59/150)^{\mathsf T}$。

</div>

<div data-mb-solution="logistic-separation-02-nonconcavity-answer" data-mb-for="logistic-separation-02-nonconcavity">

**练习 2.5 解。** 写 $L_i=\log I_i$、$\lambda_i=I_i/I$。对 $\log I$ 求导，其一阶导数是 $\overline L'=\sum_i\lambda_i L_i'$。再用 $\lambda_i'=\lambda_i(L_i'-\overline L')$，得到
$$
(\log I)''=\lambda_1 L_1''+\lambda_2 L_2''
+\lambda_1\lambda_2(L_1'-L_2')^2.
$$
因为 $L_i'=x_i(1-2\pi_i)$，还有 $L_i''=-2x_i^2w_i=-2 I_i$。

在 $\beta=\log3$，$\pi_1=3/4$、$\pi_2=81/82$，所以
$$
I_1=\frac3{16},\quad I_2=\frac{324}{1681},\qquad
L_1'=-\frac12,\quad L_2'=-\frac{160}{41}.
$$
两个 $I_i$ 都在 $[3/16,1/5)$，所以 $I<2/5$、两个 $\lambda_i>15/32$、两个 $L_i''>-2/5$。两个斜率的绝对差大于 $3$。由 $\ell''=-I$，
$$
\ell_{\rm F}''
>-\frac25+\frac12\left(-\frac25+9(15/32)^2\right)
=\frac{2025}{2048}-\frac35>0.
$$
因此惩罚目标可能有局部正曲率，即使普通逻辑似然的 Hessian 在所有有限参数处都为负。

</div>
