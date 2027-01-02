# 第六十六章　极小曲面碰到球壁时，坐标为什么变成通量模式

自由边界极小浸入在内部满足平均曲率向量为零，在边界满足浸入与球壁正交的自然边界条件。本章由体积第一变分导出两个条件，并证明位置坐标同时满足内部调和方程及 Steklov 边界方程。最后研究从保角调和坐标重新构造自由边界极小浸入的条件。

## 66.1 边缘可在球上滑动，面积的一阶变化是什么

设 $(M^m,g)$ 是紧连通光滑黎曼流形，$1\le m<N$，光滑边界 $\Sigma$ 非空。设 $F:M\to\mathbb R^N$ 是光滑等距浸入，$R>0$，满足 $F(\Sigma)\subset S_R^{N-1}$ 与 $F(M^\circ)\subset B_R^N$。令 $\nu$ 为 $M$ 的外单位法向。所谓**自由边界**，是指 $dF(\nu)$ 在边界法于球壁，亦即在球面径向方向上。单位长度和正向条件使其等价于
$$
 dF(\nu)=F/R\quad\text{在 }\Sigma .
 \tag{66.1}
$$
事实上，径向平行意味着 $dF(\nu)=\pm F/R$。函数 $|F|^2$ 在边界达到其最大值 $R^2$，故沿外法向 $\nu$ 的导数非负，从而排除负号。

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
若对所有上述变分均驻定，先取内部紧支撑的 $V$ 得到 $H^{\mathbb R}=0$，再利用任意球面切向边界速度，得到 $dF(\nu)$ 与这些速度均正交。具体可选 $V$ 在边界的值为 $dF(\nu)$ 在球面切空间中的投影，此时边界积分成为该投影的范数平方，故自由边界条件成立。反之，若 $H^{\mathbb R}=0$ 且 (66.1) 成立，两个变分项均为零。

## 66.2 位置坐标给出共同的 Steklov 值

若 $F$ 极小且具有自由边界，由 (64.1) 及 (66.1)，
$$
 \Delta_g F=0\quad\text{在 }M,\qquad
 \partial_\nu F=R^{-1}F\quad\text{在 }\Sigma .
 \tag{66.3}
$$
因此每个非零坐标函数均诱导 $M$ 的同一个正 Steklov 特征值 $1/R$。由于 $F$ 是浸入，至少存在一个非零坐标。若某坐标的迹为零，由调和 Dirichlet 问题的唯一性，该坐标本身为零。故 $\sigma_1(M,g)\le1/R$，但不能据此判定该共同特征值必为首个正值。

由调和性，积分 $\partial_\nu F$ 在边界上给零，再用 (66.3) 得边界质心为零。并且因 $|dF|^2=m$，把 Green 公式对所有坐标相加，得
$$
 \int_\Sigma F\,dS_g=0,\qquad
 m\,\operatorname{Vol}_g(M)
       =\int_M |dF|^2\,dV_g
       =\frac1R\int_\Sigma|F|^2\,dS_g=R\,\operatorname{Area}_g(\Sigma).
 \tag{66.4}
$$
例如将半径 $R$ 的 $m$ 维欧氏球体嵌入过原点的 $m$ 维平面。其内部平均曲率为零，边界的外单位法向为球壁径向。若 $m\ge2$，第五十四章的球体谱给出 $\sigma_1=1/R$，坐标恰好张成第一正特征空间；(66.4) 退化为欧氏球体积与边界面积的恒等式。

## 66.3 从保角调和坐标反过来

在维数为二时，给定光滑保角浸入 $F:(M^2,g)\to\mathbb R^N$，写诱导度量为 $\widetilde g=\ell^2 g$，其中 $\ell>0$。假设 $\Delta_gF=0$、$|F|=R$ 在边界成立，而且对原度量的外法向有 $\partial_{\nu_g}F=\sigma F$，其中 $\sigma>0$。因二维 Dirichlet 能量保角不变，$\Delta_{\widetilde g}F=0$，所以相对于诱导度量，(64.1) 给极小性。在边界取范数，得到 $\ell=|dF(\nu_g)|=\sigma R$；于是新外单位法向 $\nu_{\widetilde g}=\ell^{-1}\nu_g$ 满足
$$
 dF(\nu_{\widetilde g})=\frac1R F .
$$
由 $\Delta_{\widetilde g}|F|^2=4>0$ 可知 $|F|^2$ 不可能在内部取得最大值，故浸入的内部位于开球中。因此这些坐标条件恢复了球内的自由边界极小浸入。证明中使用了保角浸入假设；仅知若干函数满足共同的边界方程，并不能推出相应的几何结构。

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
