# 第十五章　为什么先取幂再平均，可能更接近实际印样

[上一章](14_halftone_spectral_area_and_overprint_overlap.md)把各个墨层组合的反射率按面积算术平均。若纸张使反射光在横向也传播，细小网点的读数可能与简单面积平均有系统偏差。一种经验修正是先把反射率各自取幂，平均后再变回来。本章不把经验指数当作材料通用常数；我们问的是，固定面积和基准反射率后，何时能从观测辨认这个指数，何时只能勉强拟合。

## 15.1 光谱上的幂平均

固定一个波长，令 $r_j\in[0,1]$ 是局部墨层类别 $j$ 的基准反射率，$p_j\ge0$ 是该类别面积，$\sum_jp_j=1$。对参数 $\gamma\ge1$，定义
$$
M_\gamma(r)=\left(\sum_jp_jr_j^{1/\gamma}\right)^\gamma .
$$
这属于 Yule–Nielsen 修正的光谱 Neugebauer 模型，可参照 [EPFL 印样的覆盖率校准研究](https://lspwww.epfl.ch/publications/colour/discfrsawpci_09.pdf#page=1)。实际印样还涉及墨扩散、有效覆盖率与测量条件；本章只分析给定基准输入时共同的 $\gamma$。预测多波长时先逐波长做幂平均，再对结果作线性读数；不能直接在线性合并后的通道上用相同的幂公式。

**定理 15.1（可达区间与严格单调）。** $M_\gamma$ 位于正面积类别的最小反射率与最大反射率之间，随 $\gamma$ 不增；只要这些反射率不全相同，它就严格递减。若正面积类别的反射率全正，则
$$
M_1=\sum_jp_jr_j,\qquad
\lim_{\gamma\to\infty}M_\gamma=\exp\left(\sum_jp_j\log r_j\right).
$$
若有一个正面积类别反射率为零，极限为零。

**证明。** 逐项比较最小和最大反射率的 $1/\gamma$ 次幂，给出值域。对 $0<s<t$，在幂函数 $u^{t/s}$ 上作 Jensen 得
$$
\left(\sum_jp_jr_j^s\right)^{t/s}\le\sum_jp_jr_j^t.
$$
正面积类别不全相同时严格，取 $1/t$ 次幂再令指数为 $1/\gamma$ 即得单调。若反射率全正，令 $\ell_j=\log r_j$、$\Psi(s)=\log\sum_jp_je^{s\ell_j}$，则 $\log M_\gamma=\Psi(s)/s$，其中 $s=1/\gamma$；$\Psi(0)=0$，导数 $\Psi'(0)=\sum_j p_j\ell_j$ 给几何平均极限。若部分反射率为零，$\sum_j p_jr_j^s$ 当 $s\downarrow0$ 时趋于正反射率的总面积，小于 $1$，故取 $1/s$ 次幂后趋零；全为零时本来就恒零。

**例 15.2（算术、平方根和几何三个读数）。** 裸纸与有墨类别各占一半，基准反射率为 $1$ 和 $1/4$。算术平均为 $5/8$，$\gamma=2$ 时先取平方根再平方给 $9/16$，几何平均为 $1/2$。在这个模型中改指数只能在这一段范围内调节，不能任意改变反射率。

## 15.2 何时辨得清，何时读数太挤

**定理 15.3（正反射率下的校准）。** 假设所有正面积类别均满足 $r_j>0$，且至少两类反射率不同。设
$$
s=1/\gamma,\qquad q_{s,j}=\frac{p_jr_j^s}{\sum_kp_kr_k^s}.
$$
在正面积支撑上有
$$
\frac d{d\gamma}\log M_\gamma=-D(q_s\Vert p),\qquad
D(q_s\Vert p)=\sum_jq_{s,j}\log(q_{s,j}/p_j).
$$
因此在几何平均和算术平均之间的观测值唯一确定有限的 $\gamma>1$。若两个指数都在给定的有限闭区间中，则其差的模至多等于对数读数差的模除以区间上 $D(q_{1/\gamma}\Vert p)$ 的最小值，后者严格为正。

**证明。** 由 $\log M_\gamma=\gamma\Psi(1/\gamma)$，微分得 $\Psi(s)-s\Psi'(s)$。由于 $\log(q_{s,j}/p_j)=s\ell_j-\Psi(s)$ 以及 $\Psi'(s)=\sum_j q_{s,j}\ell_j$，这恰为 $-D(q_s\Vert p)$。相对熵非负且仅在两分布相同时取零，这是 $u\log u$ 的严格凸性所给；在 $s>0$ 且反射率不恒定时 $q_s\ne p$。由端点、连续性及严格单调性得唯一性，再在固定有限区间利用中值定理和导数绝对值下界得误差估计。

设 $\sigma_\ell^2=\sum_jp_j(\ell_j-\sum_kp_k\ell_k)^2$。由 $\Psi''(0)=\sigma_\ell^2$ 和 Taylor 展开，
$$
\log M_\gamma=E_p\ell+\frac{\sigma_\ell^2}{2\gamma}+O(\gamma^{-2}),\qquad
D(q_{1/\gamma}\Vert p)=\frac{\sigma_\ell^2}{2\gamma^2}+O(\gamma^{-3}).
$$
因此大指数下导数很小；参数虽然在理想精度下唯一，但是测量误差换算成参数误差时可能被放大。

**命题 15.4（小反差的二阶修正）。** 令 $\bar r=\sum_jp_jr_j>0$、$u_j=(r_j-\bar r)/\bar r$，以 $\varepsilon=\max_j|u_j|\le1/2$ 度量反差。固定 $\gamma\ge1$ 时，
$$
M_\gamma
=\bar r\left[1-\frac{1-1/\gamma}{2}\sum_jp_j u_j^2+O_\gamma(\varepsilon^3)\right].
$$

**证明。** 置 $s=1/\gamma$。在 $|u|\le1/2$ 用 $(1+u)^s=1+su+s(s-1)u^2/2+O_s(|u|^3)$ 展开并平均。因 $\sum p_j u_j=0$，再取 $1/s$ 次幂时线性修正已经是二阶；它的系数成为 $(s-1)/2$，其平方进入四阶余项。故得到公式。当原始反射率差不大时，改变修正指数首次出现在二阶而非一阶。

## 15.3 改变重叠时，两个模型的方向可以相反

沿用上一章的两色面积公式。固定 $\gamma$ 后，幂前读数 $M_\gamma^{1/\gamma}$ 对重叠面积 $w$ 为仿射函数，斜率为
$$
\Delta_\gamma=r_{\{1,2\}}^{1/\gamma}-r_{\{1\}}^{1/\gamma}
-r_{\{2\}}^{1/\gamma}+r_\varnothing^{1/\gamma}.
$$
取 $\gamma$ 次幂递增，所以反射率随重叠的变化方向由这个斜率决定。若按裸纸、单墨一、单墨二、双墨排序，四个反射率为 $(0.95,0.45,0.45,0.05)$，则 $\Delta_1=0.10>0$，但 $\Delta_2=\sqrt{0.95}+\sqrt{0.05}-2\sqrt{0.45}<0$。后一个不等式可用两边平方得到。因而如果重叠面积和修正指数都不确定，不能把单个读数的变化直接归因为重叠，也不能把经验修正视为从材料必然导出的定律。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1（用一个光谱点定指数）。** 两个类别各半，反射率为 $1,1/4$。若观测为 $9/16$，求 $\gamma$；若改成 $0.49$ 或 $5/8$，分别是否可行？

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2（完全黑的一类不适合先取对数）。** 两类别反射率为 $0,1$，面积为 $a,1-a$，$0<a<1$。求 $M_\gamma$ 和有限指数的标定区间，解释为何不能直接套用定理 15.3 的对数证明。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3（小反差的核对）。** 两类别面积相等，反射率 $r(1+\epsilon)$、$r(1-\epsilon)$ 在 $[0,1]$，其中 $r>0$、$|\epsilon|\le1/2$。对 $\gamma=2$ 求精确平均，核对二阶修正。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4（同一几何的两个趋势）。** 用第 15.3 节的四个反射率，使两覆盖率均为 $1/2$。计算 $\gamma=1$ 时重叠两端的反射率，并证明 $\gamma=2$ 时亮暗顺序倒转。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5（把读数误差换成参数误差）。** 延续练习 15.1，求 $\gamma=2$ 的倾斜概率与 $\frac{d}{d\gamma}\log M_\gamma$。再说明为何同样的对数读数误差在大指数附近会对应更大的参数误差。

</div>
