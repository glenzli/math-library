# 第一百四十七章　整数 Hodge 类与 Noether–Lefschetz 跳跃

上一章用周期线刻画了一个固定极化类保持 $(1,1)$ 型的局部变形条件。本章进一步回答两个问题：一个整的 $(1,1)$ 类何时来自全纯线丛？在 K3 的局部周期空间中，何时会突然出现更多这样的整数类？指数正合列给出第一个问题的精确答案；可数多个周期超平面说明第二个现象为何在一般参数上不会发生。

## 147.1　Lefschetz $(1,1)$ 定理的层论证明

设 $X$ 为紧 Kähler 流形。从第 130.3 节已经使用的指数正合列
$$
               0\to\mathbb Z\to\mathcal O_X
                         \xrightarrow{\exp(2\pi i\,\cdot)}\mathcal O_X^*
                                   \to1
$$
得到一段长正合列：
$$
 H^1(X,\mathcal O_X)\to\operatorname{Pic}(X)
                       \xrightarrow{c_1}H^2(X,\mathbb Z)
                         \to H^2(X,\mathcal O_X).
\tag{147.1}
$$
连接映射为第一陈类。要识别最后一箭头，将 $\mathbb Z\to\mathcal O_X$ 分解为 $\mathbb Z\to\mathbb C\to\mathcal O_X$ 的层映射。用光滑 de Rham 复形解消常数层 $\mathbb C$，用 Dolbeault 复形解消 $\mathcal O_X$；逐次数取 $(0,k)$ 部分的映射
$$
                   \mathcal A^k\longrightarrow\mathcal A^{0,k},
                              \qquad \xi\longmapsto\xi^{0,k}
$$
与微分相容，因为 $(d\xi)^{0,k+1}=\bar\partial\xi^{0,k}$。在零次常数函数上它就是原来的包含，因此表示相应的上同调映射。结合紧 Kähler 的 Hodge 分解，得到 $H^2(X,\mathbb Z)\to H^2(X,\mathcal O_X)$ 恰为先取复上同调类，再取其 $(0,2)$ 分量（在 Dolbeault 同构下）。

整数类的实像为实类，$(2,0)$ 分量是 $(0,2)$ 分量的共轭。因此它在此映射下为零，当且仅当实像为 $(1,1)$ 型；挠整数类的实像为零，当然也属于核。由 (147.1) 正合性，得到
$$
              \operatorname{im}c_1
                  =\{c\in H^2(X,\mathbb Z):c_{\mathbb R}
                                      \text{ 属于 }H^{1,1}_{\mathbb R}(X)\}.
\tag{147.2}
$$
这就是 Lefschetz $(1,1)$ 定理的解析形式。它是一次陈类的充要刻画，不是任意高阶 Hodge 类都来自代数闭子簇的结论。

进一步若 $c_{\mathbb R}$ 有严格正的实 $(1,1)$ 代表 $\omega$，取 (147.2) 给出的全纯线丛 $L$，赋任意 Hermitian 度量 $h$。曲率类相同使 $\omega-iF_h/(2\pi)$ 为实 $d$ 恰当 $(1,1)$ 形式；由 $dd^c$ 引理，存在实 $\phi$ 使 $\omega-iF_h/(2\pi)=\frac{i}{2\pi}\partial\bar\partial\phi$。将度量改为 $e^{-\phi}h$，其归一化曲率正好成为 $\omega$。故该整 Kähler 类由正全纯线丛实现，并可由 Kodaira 嵌入定理使 $X$ 射影。反向射影流形拉回 $\mathcal O(1)$ 给整 Kähler 类。因此紧 Kähler 流形射影性的充要条件是存在整 Kähler 类，正性不可省略。

## 147.2　保持 Hodge 型别的极化在局部确实保持正性

回到第 146 章的四次 K3 局部族。取原超平面整类 $h$ 及其 Fubini–Study 曲率代表 $\omega_0>0$。在保持 $h$ 型别的子流形 $\mathcal D_h$ 附近，借助紧 Kähler 流形的小变形稳定性及其平滑度量版本（本节作为外部输入），可以在足够小参数域选择随参数平滑变化的 Kähler 度量 $g_t$，且 $g_0$ 取原 Fubini–Study 度量。固定底层流形上的闭实形式 $\omega_0$，用 $g_t$ 的 de Rham Hodge 投影取其调和代表 $\eta_t$。由于底层上同调维数不变，相应椭圆算子的零特征空间维数恒定，参数椭圆理论给 $\eta_t$ 平滑依赖于 $t$；在 $t=0$，$\omega_0$ 平行从而调和，故 $\eta_0=\omega_0$。

对 $\mathcal D_h$ 中的每个参数，$h$ 具有 $(1,1)$ 型，Kähler Hodge 理论保证其唯一调和代表 $\eta_t$ 亦是实 $(1,1)$ 型。紧性和 $\eta_t\to\omega_0$ 的一致连续性使严格正性保持：相对于 $g_0$ 的单位切向量上 $\omega_0(v,I_0v)$ 有统一正下界，复结构 $I_t$ 和 $\eta_t$ 一致逼近初始值时，$\eta_t(v,I_tv)$ 仍严格正。因此小参数上 $h$ 仍是 Kähler 整类。由第 147.1 节，存在对应正全纯线丛，故这些纤维可射影嵌入，并保持给定极化类。

在 K3 所考察的局部族中 $H^1(\mathcal O)=0$（例如由 Kähler 性及固定 $b_1=0$ 可知 $h^{0,1}=0$），所以 (147.1) 中第一项为零，第一陈类映射对全纯线丛同构类为单射。即给定该整数类的正线丛同构类是唯一的；这里不声称任意参数中的代表能自动组成全族上的一个全局线丛，只证明逐纤维的结论。

## 147.3　一般局部参数的 Picard 秩

令 $\Lambda=H^2(X,\mathbb Z)/\mathrm{torsion}$，它是秩 $22$ 的自由整数模，嵌入固定的 $V=H^2(X,\mathbb R)$。若采用前面提及的 Lefschetz 基本群定理给原四次曲面单连通，则由整数上同调 UCT 也可知 $H^2(X,\mathbb Z)$ 本来无挠；本段不需要该加强，仅讨论秩。一个非零整数类 $\delta\in\Lambda$ 属于参数 $t$ 的 $(1,1)$ 型的条件恰为
$$
                             Q(\delta,v_t)=0 .
\tag{147.3}
$$
这是周期域 $\mathcal D$ 上的一个复超平面截面。

先看无极化的全部局部族。对任一非零 $\delta$，超平面 (147.3) 不可能包含 $\mathcal D$ 的非空开集：若如此，在其任一周期点 $\ell=\mathbb Cv$，线性泛函 $Q(\delta,\cdot)$ 同时杀掉 $v$ 和二次曲面所有切向量，因此杀掉 $\ell^\perp$（由 (146.3)）；因 $Q$ 非退化，$\delta$ 必为 $v$ 的复倍数。对开集中的另一个不同周期点重复，则 $\delta$ 又为另一不同直线的向量，二者交为零，矛盾。故每一截面是相对闭且无内点的集合。$\Lambda\setminus\{0\}$ 可数，由 Baire 定理，一般局部周期点不落在任何这类截面中。对这样的纤维，$\operatorname{Pic}(X)$ 按实像计算的秩为零；不存在整 Kähler 类，因此它不射影。

再看保持 $h$ 的族 $\mathcal D_h$，每一点至少有整数类 $h$ 属于 $(1,1)$ 型。对于任意 $\delta\in\Lambda$ 不在 $\mathbb Qh$ 中（这里 $h$ 非零且为整类，$\delta$ 与 $h$ 若实线性相关就必有有理比例），其在 $h^\perp$ 上的泛函不恒零。事实上若它恒为零，$Q$ 的非退化性说明 $\delta\in\mathbb Rh$，矛盾。又 $Q|_{h^\perp}$ 非退化，重复前一段论证，可知
$$
                             \mathcal D_h\cap\{\ell:Q(\delta,\ell)=0\}
\tag{147.4}
$$
是闭且无内点的真子集。在小局部周期邻域，除去这些可数多个集合后，剩余参数稠密，所有整 $(1,1)$ 类的有理张成空间恰为 $\mathbb Qh$，即 Picard 秩为 $1$。由第 147.2 节，这些纤维仍为射影型。

## 147.4　跳跃超平面的局部几何

保持既定极化的族中，使另一整数类 $\delta\notin\mathbb Qh$ 亦成为 $(1,1)$ 型的条件 (147.4)，是 Noether–Lefschetz 跳跃位置的周期描述。在相交处，投影 $\delta_\perp=\delta-\frac{Q(\delta,h)}{Q(h,h)}h$ 非零、位于 $h^\perp$，且也为实 $(1,1)$ 型。由第 145 章的 Hodge 指标定理有 $Q(\delta_\perp,\delta_\perp)<0$，所以它不可能为当前各向同性周期 $v$ 的复倍数。于是其线性泛函在 $\mathcal D_h$ 的切空间并不恒为零（否则又会推出 $\delta_\perp$ 为 $v$ 的复倍数），故在这种相交处是一个光滑复余维一的局部超曲面条件。没有相交的超平面不产生实际跳跃位置。

例如在包含直线 $C$ 的 Fermat 四次曲面处，$h^2=4,\ C^2=-2,\ h\cdot C=1$，所以 $C$ 与 $h$ 不成比例（甚至实比例也不可能：二者平方的符号不同）。两者都为整数 $(1,1)$ 类，于是该曲面在某个保持 $h$ 的跳跃超曲面上；其 Picard 秩至少为 $2$。在该处稍作仍保持极化的一般变形，周期离开所有此类超曲面，Picard 秩降到 $1$。这个局部论证不需要全球 K3 Torelli 定理，但也不对所有跳跃分层的全局连通性作断言。

## 习题

<div data-mb-exercise="ch147-ex01">

**练习 147.1。** 从 de Rham 到 Dolbeault 的投影 $\xi\mapsto\xi^{0,k}$ 推导指数正合列中 $H^2(X,\mathbb Z)\to H^2(X,\mathcal O_X)$ 的 Hodge 型别描述，并解释整数类的实性为何重要。

</div>

<div data-mb-exercise="ch147-ex02">

**练习 147.2。** 设 $c$ 为紧 Kähler 流形上的整 Kähler 类。由 (147.2) 和 $dd^c$ 引理证明存在曲率归一化为该 Kähler 形式的全纯线丛度量，写出改度量的正确符号。

</div>

<div data-mb-exercise="ch147-ex03">

**练习 147.3。** 设固定极化 $h$ 的平方为 $4$，某个整数 $(1,1)$ 类 $\delta$ 在一个极化 K3 纤维上满足 $h\cdot\delta=2,\ \delta^2=0$。求 $\delta_\perp$ 的平方，说明这给一个真正的局部额外型别条件。

</div>

<div data-mb-exercise="ch147-ex04">

**练习 147.4。** 在未极化的 K3 局部周期邻域中，证明对任意非零整数类 $\delta$，条件 $Q(\delta,v)=0$ 的解集不能包含一个开邻域。再说明为什么可数并的补集仍有稠密点。

</div>

<div data-mb-exercise="ch147-ex05">

**练习 147.5。** 若一个极化 K3 纤维具有实像 Picard 秩 $1$，且极化 $h$ 在整格中原始，证明模挠的全部整数 $(1,1)$ 类均为 $h$ 的整数倍。说明当 $h$ 不原始时能否仍推出这个整数倍结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十七章)
