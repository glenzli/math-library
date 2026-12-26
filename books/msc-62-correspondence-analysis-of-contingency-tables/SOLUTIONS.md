# 习题解答

## 第一章

<div data-mb-solution="solve-corr-ch01-ex01" data-mb-for="corr-ch01-ex01">

**习题 1.1 解。** 总计数为 $9$，两组边际均为 $(2/3,1/3)^{\mathsf T}$。第一行除以行总量 $6$，第二行除以行总量 $3$，均得到 $(2/3,1/3)$，恰好等于列质量。每个行轮廓与重心的距离都是零，故总惯量为零。直接相乘也有 $P=rc^{\mathsf T}$，所以 $S=0$，秩与主坐标的维数均为零。

</div>

<div data-mb-solution="solve-corr-ch01-ex02" data-mb-for="corr-ch01-ex02">

**习题 1.2 解。** 两行重心写成 $c^{\mathsf T}=r_1 f_1+r_2 f_2$，因此 $f_1-c^{\mathsf T}=r_2(f_1-f_2)$、$f_2-c^{\mathsf T}=-r_1(f_1-f_2)$。在 $\chi^2$ 平方距离的定义中代入，得到

$$
\mathcal I=(r_1 r_2^2+r_2 r_1^2)d_c^2(f_1,f_2)
=r_1r_2d_c^2(f_1,f_2).
$$

题给表中 $r=(1/3,2/3)^{\mathsf T},c=(1/3,1/3,1/3)^{\mathsf T}$，两个轮廓分别为 $(1,0,0)$、$(0,1/2,1/2)$。因此平方距离为 $3(1+1/4+1/4)=9/2$，惯量为 $(2/9)(9/2)=1$，Pearson 统计量为 $6$。

</div>

<div data-mb-solution="solve-corr-ch01-ex03" data-mb-for="corr-ch01-ex03">

**习题 1.3 解。** 第一行与第三列质量为零，应删去。留下的表是 $\operatorname{diag}(2,3)$，故 $P=\operatorname{diag}(2/5,3/5)$、$r=c=(2/5,3/5)^{\mathsf T}$。标准化残差

$$
S=I_2-\sqrt r\,\sqrt r^{\mathsf T}
$$

是到 $\sqrt r$ 正交补的投影，因为 $\|\sqrt r\|=1$。所以唯一的正奇异值为 $1$，惯量也为 $1$。表中留下的两个零格在独立表中各有正质量，因此必须以 $P_{ij}=0$ 进入差值 $P_{ij}-r_i c_j$。若仅去掉这两个单格，就把完整矩形变成了缺格的观测，无法沿用对全部单格的标准化残差和列联表公式。

</div>

<div data-mb-solution="solve-corr-ch01-ex04" data-mb-for="corr-ch01-ex04">

**习题 1.4 解。** 行轮廓为 $(1,0)$ 与 $(0,1)$，列质量是 $(\varepsilon,1-\varepsilon)^{\mathsf T}$。其平方距离为

$$
\frac1\varepsilon+\frac1{1-\varepsilon}=
\frac1{\varepsilon(1-\varepsilon)}.
$$

由两行惯量公式乘以 $r_1r_2=\varepsilon(1-\varepsilon)$，总惯量恒等于 $1$。原表减去独立表后的四个格子，绝对值都为 $\varepsilon(1-\varepsilon)$，所以绝对值和为 $4\varepsilon(1-\varepsilon)$。随 $\varepsilon\downarrow0$，原始差趋于零、惯量不变，而轮廓平方距离趋于无穷。距离使用的质量尺度也随表变化。

</div>

<div data-mb-solution="solve-corr-ch01-ex05" data-mb-for="corr-ch01-ex05">

**习题 1.5 解。** 总量为 $12$，两边质量均匀。令 $J_3=\mathbf1_3\mathbf1_3^{\mathsf T}$，则 $N=I_3+J_3$，从而

$$
S=\frac14\left(I_3-\frac13J_3\right).
$$

括号内是到全一向量正交补的投影，故两个正奇异值均为 $1/4$，总惯量为 $2(1/4)^2=1/8$。乘上 $D_r^{-1/2}=\sqrt3\,I_3$ 后，任意两行变换轮廓的差为 $(\sqrt3/4)(e_i-e_{i'})^{\mathsf T}$，其平方范数为 $3/8$，即相应的 $\chi^2$ 平方距离。两轴所在平面由全一方向的正交补确定，其内的任一组正交单位轴都能用于同一个分解。换轴只对完整平面内的坐标作正交变换。

</div>

## 第二章

<div data-mb-solution="solve-corr-ch02-ex01" data-mb-for="corr-ch02-ex01">

**习题 2.1 解。** 两边质量为 $r=(1/2,1/2)^{\mathsf T}$、$c=(3/4,1/4)^{\mathsf T}$。正奇异方向可取 $u=(1,-1)^{\mathsf T}/\sqrt2$、$v=(1,-\sqrt3)^{\mathsf T}/2$，与两组平方根质量正交。由 $S_{11}=(1/2-3/8)/\sqrt{(1/2)(3/4)}$，再除以 $u_1v_1$，得到奇异值 $\sigma=1/\sqrt3$。所以

$$
A=(1,-1)^{\mathsf T},\quad
B=(1/\sqrt3,-\sqrt3)^{\mathsf T},\quad
F=(1/\sqrt3,-1/\sqrt3)^{\mathsf T},\quad
G=(1/3,-1)^{\mathsf T}.
$$

两行轮廓分别为 $(1,0)$、$(1/2,1/2)$，按各轮廓对 $B$ 取重心，依次得到 $1/\sqrt3$ 与 $-1/\sqrt3$。两列轮廓为 $(2/3,1/3)$、$(0,1)$，按它们对 $A$ 取重心得到 $1/3$ 与 $-1$。重构给

$$
P_{22}=(1/2)(1/4)\bigl[1+(1/\sqrt3)(-1)(-\sqrt3)\bigr]=1/4.
$$

</div>

<div data-mb-solution="solve-corr-ch02-ex02" data-mb-for="corr-ch02-ex02">

**习题 2.2 解。** 两行相加后，各列的总质量不变。设相同轮廓为 $f$，其变换后的中心化轮廓是 $z=(f-c^{\mathsf T})D_c^{-1/2}$。标准化残差对应的两行原为 $\sqrt{r_1}z,\sqrt{r_2}z$，对 $S^{\mathsf T}S$ 的贡献为 $(r_1+r_2)z^{\mathsf T}z$。合并后的行质量为 $r_1+r_2$、轮廓仍为 $f$，其贡献仍是该值，其余行的贡献也不变。

因此正特征值、正奇异值及其平方和均保持。因为某行的主坐标是其变换轮廓在 $V$ 上的坐标 $zV$，若选择同一组 $V$，合并行拥有原两行共同的主坐标，其他行坐标逐一保持。

</div>

<div data-mb-solution="solve-corr-ch02-ex03" data-mb-for="corr-ch02-ex03">

**习题 2.3 解。** 两个奇异值是 $\sigma_1=3/4,\sigma_2=1/2$，所以只保留第一轴后的误差是 $\sigma_2^2=1/4$。若其他秩一矩阵 $H$ 也达到这一误差，令 $\Pi$ 为其列空间的投影，$w_i=\|\Pi u_i\|^2$。由 $w_1+w_2\le1$，

$$
\sigma_1^2 w_1+\sigma_2^2 w_2
\le \sigma_2^2+(\sigma_1^2-\sigma_2^2)w_1.
$$

达到最小误差必须使左侧达到 $\sigma_1^2$。因为 $\sigma_1^2-\sigma_2^2>0$，这要求 $w_1=1$，故列空间为 $\operatorname{span}(u_1)$。平方误差分解还要求 $\|\Pi S-H\|_{\mathrm F}^2=0$，所以 $H=\Pi S=S_1$。这一唯一的最优矩阵对应重构格 $P^{(1)}_{13}=-1/72$，所以保持边际且逐格非负的秩一残差方案均无法达到 $1/4$。

</div>

<div data-mb-solution="solve-corr-ch02-ex04" data-mb-for="corr-ch02-ex04">

**习题 2.4 解。** 行质量为 $(1/10,2/5,1/2)^{\mathsf T}$，列质量为 $(1/2,1/2)^{\mathsf T}$。若一行轮廓是 $(a,1-a)$，其标准化中心轮廓是 $\sqrt2(a-1/2)(1,-1)$，投影到单位方向 $(1,-1)/\sqrt2$ 得主坐标 $2a-1$。三行的第一个轮廓概率是 $1,3/4,1/5$，故主坐标为 $1,1/2,-3/5$。

三行在该轴上的加权平方贡献分别为 $1/10,1/10,9/50$，相加得 $\sigma_1^2=19/50$。各自除以总值给相对贡献 $5/19,5/19,9/19$。第一行离重心最远，但第三行质量较大，所以贡献最多。

</div>

<div data-mb-solution="solve-corr-ch02-ex05" data-mb-for="corr-ch02-ex05">

**习题 2.5 解。** 在第 $\ell$ 条轴上，重心公式给 $F_{i\ell}=\sum_j (P_{ij}/r_i)B_{j\ell}$。用行轮廓作权对平方函数应用 Jensen 不等式，得到

$$
\sigma_\ell^2=\sum_i r_i F_{i\ell}^2
\le\sum_{ij}P_{ij} B_{j\ell}^2
=\sum_j c_j B_{j\ell}^2=1.
$$

最后一步来自列标准坐标的归一化。若 $P$ 逐格为正，每个行轮廓的全部权重都正。$B_{\cdot\ell}$ 的加权均值为零、加权平方和为一，所以该列不可能是常数。平方函数的严格凸性使每一行的 Jensen 不等式严格，因而 $\sigma_\ell<1$。反过的边界例子可取 $P=\operatorname{diag}(1/2,1/2)$。其两边质量都是正的，标准化残差是到 $(1,1)^{\mathsf T}$ 正交补的投影，唯一的正奇异值为一。

</div>
