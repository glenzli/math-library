# 第六十六章　极小曲面碰到球壁时，坐标为什么变成通量模式

把圆盘放在球中，可以把它的边缘钉死，也可以让边缘沿球壁滑动。两种情况下内部的面积方程一样，边界却不一样：能滑动的边缘还要消去沿球壁的面积变分。对极小浸入，这一额外条件恰好把环境坐标的法向导数规定成同一个常数倍，而球的半径把这个常数直接定了下来。先把边缘的变分从面积里单独分出来，就能看见系数为什么来自半径，而不是曲面自身的曲率。

## 66.1 边缘可在球上滑动，面积的一阶变化是什么

设 $(M^m,g)$ 是紧连通光滑黎曼流形，$1\le m<N$，光滑边界 $\Sigma$ 非空。设 $F:M\to\mathbb R^N$ 是光滑等距浸入，$R>0$，满足 $F(\Sigma)\subset S_R^{N-1}$ 与 $F(M^\circ)\subset B_R^N$。令 $\nu$ 为 $M$ 的外单位法向。所谓**自由边界**，是指 $dF(\nu)$ 在边界法于球壁，亦即在球面径向方向上。单位长度和正向条件使其等价于
$$
 dF(\nu)=F/R\quad\text{在 }\Sigma .
 \tag{66.1}
$$
的确，径向平行使 $dF(\nu)=\pm F/R$；函数 $|F|^2$ 在边界达到最大值 $R^2$，沿 $\nu$ 的导数非负，排除了负号。

为计算自然边值问题，考虑任意光滑小变分 $F_t$，$F_0=F$，要求 $F_t(\Sigma)\subset S_R^{N-1}$，不钉定边界点；变分的内部只要求是 Euclidean 浸入。写 $V=\partial_tF_t|_0$，则边界上 $V\cdot F=0$。任何满足此条件的光滑沿浸入向量场都能实现：从 $F+tV$ 开始，在边界将它归一为 $R(F+tV)/|F+tV|$，两者的差从二阶开始；在边界法向邻域沿短法线延拓这项差，用光滑截断函数拼回内部。小 $t$ 下仍是浸入，因为原微分在紧 $M$ 上一致满秩；且一阶速度仍为 $V$。

将 $V$ 的切向部分写为 $dF(X)$、法向部分写为 $V^\perp$。诱导度量的导数来自 $D V$，体积分因子的一阶导数为它的度量变分半迹，也就是
$$
 \sum_{i=1}^m \langle D_{e_i}V,dF(e_i)\rangle.
$$
对切向部分，和为 $\operatorname{div}_g X$。法向部分由 $\langle V^\perp,dF(e_i)\rangle=0$ 求导，和为 $-\sum_i\langle V^\perp,B^{\mathbb R}(e_i,e_i)\rangle=-m\langle H^{\mathbb R},V^\perp\rangle$。因此积分散度得第一变分
$$
 \left.\frac{d}{dt}\right|_0\operatorname{Vol}_{F_t^*g_{\mathbb R^N}}(M)
 =-m\int_M\langle H^{\mathbb R},V\rangle\,dV_g
             +\int_\Sigma\langle dF(\nu),V\rangle\,dS_g.
 \tag{66.2}
$$
若对所有这类变分驻定，先用内部紧支撑的 $V$ 得 $H^{\mathbb R}=0$，再用边界上任意的球面切向速度得 $dF(\nu)$ 与这些速度都正交。后一结论也可由选择 $V$ 的边界值为 $dF(\nu)$ 在球面切空间上的投影推出，边界积分就成为该投影的范数平方。于是得到自由边界条件。反过来，若 $H^{\mathbb R}=0$ 且 (66.1) 成立，两项均为零。这解释了为什么内点极小还不够，还必须有与球壁正交的边缘。

## 66.2 位置坐标给出共同的 Steklov 值

若 $F$ 极小且具有自由边界，由 (64.1) 及 (66.1)，
$$
 \Delta_g F=0\quad\text{在 }M,\qquad
 \partial_\nu F=R^{-1}F\quad\text{在 }\Sigma .
 \tag{66.3}
$$
因此每个非零坐标函数都给 $M$ 的同一个正 Steklov 特征值 $1/R$。至少有一个非零坐标：否则 $F$ 不可能是浸入。如果某个坐标的迹为零，由调和 Dirichlet 唯一性该坐标本身为零。故 $\sigma_1(M,g)\le1/R$，但这里没有证明这个共同值必然是首值。

由调和性，积分 $\partial_\nu F$ 在边界上给零，再用 (66.3) 得边界质心为零。并且因 $|dF|^2=m$，把 Green 公式对所有坐标相加，得
$$
 \int_\Sigma F\,dS_g=0,\qquad
 m\,\operatorname{Vol}_g(M)
       =\int_M |dF|^2\,dV_g
       =\frac1R\int_\Sigma|F|^2\,dS_g=R\,\operatorname{Area}_g(\Sigma).
 \tag{66.4}
$$
平面圆盘是最简单的检验。把半径 $R$ 的 $m$ 维圆球体嵌入通过原点的 $m$ 维平面，内部平均曲率为零，边缘的外单位法向就是径向。若 $m\ge2$，第五十四章的球体谱给 $\sigma_1=1/R$，其坐标正好产生首个正空间；(66.4) 退为 Euclidean 球体的面积和边界面积恒等式。

## 66.3 从保角调和坐标反过来

在维数为二时，给定光滑保角浸入 $F:(M^2,g)\to\mathbb R^N$，写诱导度量为 $\widetilde g=\ell^2 g$，其中 $\ell>0$。假设 $\Delta_gF=0$、$|F|=R$ 在边界成立，而且对原度量的外法向有 $\partial_{\nu_g}F=\sigma F$，其中 $\sigma>0$。因二维 Dirichlet 能量保角不变，$\Delta_{\widetilde g}F=0$，所以相对于诱导度量，(64.1) 给极小性。在边界取范数，得到 $\ell=|dF(\nu_g)|=\sigma R$；于是新外单位法向 $\nu_{\widetilde g}=\ell^{-1}\nu_g$ 满足
$$
 dF(\nu_{\widetilde g})=\frac1R F .
$$
而 $\Delta_{\widetilde g}|F|^2=4>0$ 保证 $|F|^2$ 不可能在内部达到最大，故内部落在开球里。因此此时坐标的 Steklov 条件确实恢复了球内的自由边界极小浸入。这里使用了**保角浸入**，仅有一组满足共同边界方程的函数，仍不能自动恢复几何。

## 习题

<div data-mb-exercise="ch66-ex01">

**练习 66.1。** 对通过原点的 $m$ 维 Euclidean 半径 $R$ 球体（$m\ge2$），计算自由边界坐标产生的特征值与它们张成的维数，并由完整球体谱检查该空间正好是首个正特征空间。

</div>

<div data-mb-exercise="ch66-ex02">

**练习 66.2。** 对任一自由边界极小浸入 $F:M^m\to\overline B_R^N$，计算 $\Delta_g |F|^2$ 与边界法向导数。用它们重新推导 (66.4) 的面积关系，并写出 $\Delta_g u=-1$、$u|_\Sigma=0$ 的扭转函数。

</div>

<div data-mb-exercise="ch66-ex03">

**练习 66.3。** 在任意维数 $m\ge1$，设等距浸入 $F$ 仅满足边界 $|F|=R$，并满足共同方程 $\Delta_g F=0$、$\partial_\nu F=\sigma F$，$\sigma>0$。证明它的内部自动落在开球里，$\sigma=1/R$，且浸入极小并具有自由边界。

</div>

<div data-mb-exercise="ch66-ex04">

**练习 66.4。** 取一个半径 $R$ 球内的自由边界极小浸入，将 $F$ 改成 $sF$（$s>0$，定义域用新诱导度量）。追踪 $dF(\nu)$、坐标 Steklov 值、体积与边界面积的变化，核对 (66.4)。

</div>

<div data-mb-exercise="ch66-ex05">

**练习 66.5。** 对自由边界极小浸入，证明逐坐标的矩阵恒等式 $\int_\Sigma F_i F_j\,dS_g=R\int_M\langle\nabla F_i,\nabla F_j\rangle\,dV_g$。设边界坐标函数的线性张成维数为 $d$，由此和 (66.3) 说明 $\sigma_d\le1/R$（有序谱从 $\sigma_0=0$ 起数）。

</div>

[查看本章题解](SOLUTIONS.md#第六十六章)
