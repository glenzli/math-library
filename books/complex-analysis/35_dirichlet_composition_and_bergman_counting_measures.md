# 第三十五章　把一个解析函数塞进另一个，面积会被读过多少次

在圆盘上换坐标时，如果新坐标是一一对应，导数平方的 Jacobian 恰好消去，能量只需在像区域内算一遍。可如果一个点有好几个原像，同一片区域就会被重复计费。即使像只在一个点贴近圆周，复合算子也可能紧，或者完全不紧；区别不是“有没有碰到边”，而是越靠近圆周时，像在各个小窗里覆盖了多大面积。

## 35.1 导数变形后，算的是盖数加权的面积

记 $C_\varphi f=f\circ\varphi$，其中 $\varphi:\mathbb D\to\mathbb D$ 非常值且全纯。记 $n_\varphi(w)$ 为 $w$ 的盘内原像个数（按重数，允许无穷）。链式法则与全纯面积公式给
$$
 \|C_\varphi f\|_{\mathcal D}^2
  =|f(\varphi(0))|^2+\int_{\mathbb D}|f'(w)|^2\,\mathrm d\mu_\varphi(w),
 \qquad \mathrm d\mu_\varphi=n_\varphi\,\mathrm dA .
 \tag{35.1}
$$
面积公式可以在临界点外的可数个单叶小片上使用普通换元，再把小片断成互不重叠的可测片求和。临界值至多可数，改变这些点上的重数不影响积分。若 $\varphi$ 常值，算子就是点值泛函接常数函数，秩一且紧，可单独处理。

[上一章](34_analytic_dirichlet_energy_and_douglas_boundary_formula.md)说明固定点值是有界泛函，且锚定的 $f\mapsto f'$ 等距满射到 $A^2$。所以 $C_\varphi$ 有界当且仅当 $A^2\hookrightarrow L^2(\mu_\varphi)$ 有界，两者也同时紧或同时不紧。紧性的两向都能用同一个判据验证：在 (35.1) 中对函数差作估计；一边若有紧嵌入，从任意有界序列依次取导数的加权范数 Cauchy 子列、再取点值的 Cauchy 子列；反过来若复合算子紧，则任意有界 $A^2$ 序列取锚定原函数，复合的 Cauchy 子列通过 (35.1) 控制导数在 $L^2(\mu_\varphi)$ 的差。

## 35.2 Bergman 小窗比 Hardy 多一个幂

圆弧 $I$ 的归一长度记为 $h=|I|\in(0,1]$，对应边箱
$$
 S(I)=\{r\zeta:\zeta\in I,\ 1-h\le r<1\}.
$$
它在归一面积下的大小与 $h^2$ 同阶。与[第三十章 Hardy 小窗](30_hardy_carleson_embedding_and_kernel_testing.md)的 $h$ 界不同，这里控制的是二维的面积均值。

**定理 35.1（平方 Bergman 面积嵌入）。** 对正 Borel 测度 $\mu$，$A^2\hookrightarrow L^2(\mu)$ 有界，当且仅当
$$
 \sup_I\frac{\mu(S(I))}{|I|^2}<\infty ;
 \tag{35.2}
$$
它紧，当且仅当这个比随 $|I|\to0$ 一致趋零，且 $\mu(\mathbb D)<\infty$。

**证明。** 当 $h$ 较小时，令 $a=(1-h)\zeta_I$，其中 $\zeta_I$ 为圆弧中点。作为单位向量的 Bergman 核
$$
 k_a(z)=\frac{1-|a|^2}{(1-\bar a z)^2}
$$
在 $S(I)$ 上满足 $|1-\bar a z|\le C h$ 且 $1-|a|^2\ge h$，因此 $|k_a(z)|^2\ge c h^{-2}$；用它测试有界性得到 (35.2)，大弧只需用常数一测试。又 $k_a$ 在 $|a|\to1$ 时弱收敛到零：任意多项式 $p$ 与 $k_a$ 的内积是 $(1-|a|^2)p(a)$，而多项式稠密且核范数为一。若嵌入紧，核的加权范数必须趋零，于是得到小窗一致消失。

反过来，用二进弧 $I$ 和其相应的环带半层组成 Whitney 片：
$$
 Q_I=\{r\zeta:\zeta\in I,\ h/2<1-r\le h\},\qquad h=|I|.
$$
允许内圆盘用有限片补齐。对 $z\in Q_I$，半径 $c h$ 的盘严格内含于 $\mathbb D$；这些小盘并入一个稍宽、且 $1-r$ 仍与 $h$ 可比的片 $Q_I^*$。所有扩大后的片重叠次数有统一上界：固定一点只能落进相邻的少数径向层，每层只能遇见相邻的少数角向弧。面积次平均不等式给 $|g(z)|^2\le C h^{-2}\int_{Q_I^*}|g|^2\,\mathrm dA$。乘 $\mu(Q_I)\le \mu(S(I))$ 再求和，就从 (35.2) 得有界嵌入。若小窗比一致趋零，同一估计用于外圈片时，其常数可以任意小；余下内圆盘上的嵌入紧，因为有界 $A^2$ 序列可在内紧集取一致收敛子列，且 $\mu$ 有限。故整体是紧算子的范数极限。$\square$

## 35.3 两个都触边的单叶像，结论却不同

对单叶 $\varphi$，从 (35.1)–(35.2) 见任何这样的 $\varphi$ 都给有界复合算子，因为 $\mu_\varphi$ 只是 $\varphi(\mathbb D)$ 上的普通面积。紧性还要比较像在窄小窗中所占的比例。

- 若 $\varphi(z)=(1+z)/2$，像盘在 $1$ 处内切单位圆。用 $w=re^{i\theta}$ 描述像就是 $r<\cos\theta$。每个以 $1$ 为中心、足够小的边箱，都包含一个角宽与深度均为 $h$ 固定倍数的子片，其中 $1-r\ge h/2$、$|\theta|\le h/2$ 保证 $r<\cos\theta$。所以盒内像面积不小于 $c h^2$，复合算子不紧。
- 反之，可取单连通像域 $\Omega_\sharp=\{x+iy:\ 1/2<x<1,\ |y|<(1-x)^2\}$，再用 [Riemann 映射定理](13_riemann_mapping_theorem.md)得到一个单叶 $\varphi$。它仍可无限贴近边界点 $1$，但对 $t=1-x$ 有 $1-|w|\ge t/2$，所以任一深度 $h$ 的盒只看到 $0<t\le2h$；而这个区域总面积至多 $\int_0^{2h}2t^2\,\mathrm dt=O(h^3)$。小窗面积比消失，所以算子紧。

在本例中，两种结论都不需要直接研究边界迹的点值。关键变量是 $\varphi$ 的面积盖数，而不是圆周接触点的数量。更细的接触集和紧性问题可见[关于 Dirichlet 复合算子与接触集容量的论文](https://www.sciencedirect.com/science/article/pii/S002212361200448X)。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　圆盘收缩的算子谱。** 对 $\varphi(z)=rz$、$0<r<1$，在 Dirichlet 单项式正交归一基下求 $C_\varphi$ 的对角元与有限秩截断误差，验证紧性。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　有限覆盖把能量放大多少。** 对 $\varphi(z)=z^m$、整数 $m\ge1$，用面积盖数和系数两种方法求 $C_\varphi$ 的范数，并说明为何不紧。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　缩小角宽不代表内切盘会被小窗压小。** 直接验证 $\varphi(z)=(1+z)/2$ 的像盘内条件 $r<\cos\theta$，再给一个明确的子片和 $h^2$ 面积下界，推出非紧性。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　接触圆周的细尖区域。** 核对 $\Omega_\sharp$ 被单位盘包含、单连通，且其中存在 $|w|\to1$ 的点列；用 (35.2) 核对其对应 $C_\varphi$ 仍紧。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　边界附近的径向幂密度。** 令 $\mathrm d\mu=(1-|w|)^\beta\,\mathrm dA$，其中 $\beta>-1$。计算小弧盒的面积比的量级，判定平方 Bergman 嵌入何时有界、何时紧。

</div>
