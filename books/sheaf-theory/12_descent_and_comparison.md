# 第十二章　下降与站点比较

从三点集到两点集的满射，有一个目标点的两个原像。同一目标点上的数据能否下降，取决于这两个原像是否给出相同结果。若要粘合的是局部对象，还要在三重交叠检查两个换基的复合。把每一层纤维积都写出来，可看到这两种问题为何用同一个覆盖图形。这个图形在覆盖族改变时也可以细化，从而使我们比较不同的站点。

## 12.1 覆盖的 Čech 神经

设一个范畴有当前需要的反复拉回，且 $p:T\to U$ 是覆盖。令

$$
T^{[n]}=\underbrace{T\times_U\cdots\times_U T}_{n+1\text{ 个}}\qquad(n\ge0).
$$

面映射删除一个坐标，退化映射重复一个坐标，这些操作保持各坐标在 $U$ 上的像，构成一个增广单纯对象 $T^{[\bullet]}\to U$，称为 Čech 神经。单纯恒等式在这里来自删除及重复坐标的组合规则。对离散集合，取 $T=\{a,b,c\}$、$U=\{0,1\}$，把 $a,b$ 都送到 $0$，把 $c$ 送到 $1$。第 $n$ 层为 $\{a,b\}^{n+1}\amalg\{(c,\ldots,c)\}$，第 $1$ 层有五个元素。

对取值于集合的层，$F(U)$ 是 $F(T)\rightrightarrows F(T^{[1]})$ 的等化子。若 $s\in F(T)$ 满足这两种限制相同，则在每个 $T^{[n]}$ 上沿任何一个坐标投影得到相同的数据，因为任意两个坐标一起给出到 $T^{[1]}$ 的映射。这族数据与删除和重复坐标相容，且由零次的 $s$ 唯一确定。于是集合值的余单纯相容族由第一对箭头的等化子给出。

局部对象的下降数据还含交叠上的同构。在线丛情形，第 5 章的条件 $g_{ij}g_{jk}=g_{ik}$ 正是说在三重交叠上两次换基和一次换基结果相同。存在全局对象时称这些数据有效。第 5 章通过匹配系数族证明过这种线丛粘合的有效性。

## 12.2 紧 Hausdorff 满覆盖上的连续映射

**命题 12.1.** 在紧 Hausdorff 空间及有限联合满射覆盖的站点上，任取紧 Hausdorff 空间 $Z$，可表预层 $X\mapsto\operatorname{Hom}(X,Z)$ 为层。证明中的粘合构造也适用于目标 $Z$ 为任意拓扑空间。

**证明.** 合并有限覆盖 $(T_i\to X)_i$，得到有限不交并 $T=\coprod_iT_i$ 及连续满射 $p:T\to X$。该 $T$ 紧，$X$ Hausdorff，因此闭集的像紧且闭，$p$ 为闭映射。这使连续满射 $p$ 成为商映射。若 $p^{-1}(A)$ 开，则闭补集的像是 $X\setminus A$，所以 $A$ 开。

匹配的连续映射 $T_i\to Z$ 合为一个连续映射 $h:T\to Z$，且在任意同一 $p$ 纤维的两点上取值相同。于是定义 $g:X\to Z$，令 $g(x)$ 为该纤维上的共同值。对 $Z$ 中开集 $O$，$p^{-1}(g^{-1}(O))=h^{-1}(O)$ 开，由商拓扑知 $g^{-1}(O)$ 开。故 $g$ 连续，并由 $p$ 满射性唯一。空覆盖时目标对象为空空间，空映射的唯一性给出同样结论。命题 11.4 给出层性质。$\square$

例如，将闭区间 $[0,1]$ 的两个端点识别为圆周上的一点，取 $p(t)=e^{2\pi i t}$。在 $[0,1]\times_{S^1}[0,1]$ 中，除了对角线还有 $(0,1)$ 和 $(1,0)$。所以一个连续函数 $h:[0,1]\to Z$ 下降到圆周恰要求 $h(0)=h(1)$。$h(t)=\cos(2\pi t)$ 满足这一条件，$h(t)=t$ 的两端值则形成具体的匹配失败。

## 12.3 稠密全子范畴上的比较

设 $\mathcal C$ 的覆盖由前章的指定覆盖族生成，$\mathcal D\subseteq\mathcal C$ 是全子范畴，即 $\mathcal D$ 中两对象之间的箭头和它们在 $\mathcal C$ 中之间的箭头相同。假设 $\mathcal C$ 中每个对象都有一个由 $\mathcal D$ 的对象组成的指定覆盖。对 $\mathcal D$ 的对象 $D$，在 $\mathcal D$ 中的筛 $S$ 若在 $\mathcal C$ 中生成覆盖筛，就称它覆盖 $D$。写 $\langle S\rangle_{\mathcal C}$ 表示该生成筛。

**命题 12.2.** 上述覆盖筛定义了 $\mathcal D$ 上的 Grothendieck 拓扑。

**证明.** 最大筛含恒等箭头，故覆盖。若 $S$ 覆盖，沿 $\mathcal D$ 中 $f$ 拉回。给定 $g:T\to\operatorname{dom}(f)$ 属于 $f^*\langle S\rangle_{\mathcal C}$，可写 $fg=sh$，其中 $s\in S$。用 $\mathcal D$ 的对象覆盖 $T$。对该覆盖的每个成员 $e:D'\to T$，箭头 $he$ 在 $\mathcal D$ 中，因为两端在其中。故 $ge\in f^*S$。因此 $g^*\langle f^*S\rangle_{\mathcal C}$ 含一个覆盖族。由已知 $f^*\langle S\rangle_{\mathcal C}$ 覆盖及 $\mathcal C$ 中的局部传递，$\langle f^*S\rangle_{\mathcal C}$ 覆盖。

对传递性，若 $R$ 覆盖 $\mathcal D$ 中的目标，且 $T$ 沿每个 $r\in R$ 拉回后覆盖，则 $r^*\langle T\rangle_{\mathcal C}$ 含 $\langle r^*T\rangle_{\mathcal C}$ 而覆盖。$\langle R\rangle_{\mathcal C}$ 的每个箭头经某个 $r$ 分解，再拉回仍覆盖。因此 $\langle T\rangle_{\mathcal C}$ 覆盖，$T$ 覆盖。$\square$

**定理 12.3（比较）.** 沿 $\mathcal D\subseteq\mathcal C$ 限制给出集合值层范畴的等价。

**证明.** 首先设 $F$ 是 $\mathcal C$ 上的层。给定 $\mathcal D$ 中的覆盖筛 $S$ 上的匹配族，对任意 $\mathcal C$ 中的分解 $g=sh\in\langle S\rangle_{\mathcal C}$，以 $s$ 上的截面沿 $h$ 限制来定义 $g$ 上的截面。一个 $g$ 若有两份分解，用 $\mathcal D$ 的对象覆盖它的源。限制到这些覆盖成员后，两份分解变为 $\mathcal D$ 中的分解，自然性使取值相同。$F$ 的分离性使原先在 $g$ 上的两个值相同。这个定义因而给出生成筛上的匹配族，可在 $\mathcal C$ 中唯一粘合。故 $F$ 限制后是层。

反过来，设 $G$ 是 $\mathcal D$ 上的层。对 $U\in\mathcal C$，定义 $F_G(U)$ 为对每条 $a:D\to U$、$D\in\mathcal D$ 给定 $s_a\in G(D)$ 的族，要求对 $\mathcal D$ 的箭头 $b:D'\to D$，$s_{ab}=s_a|_b$。限制用预复合给出预层。若 $U\in\mathcal D$，此取值通过 $s_{\operatorname{id}_U}$ 识别为 $G(U)$。

取 $\mathcal C$ 中覆盖筛 $R$ 上的匹配族 $\chi:R\to F_G$。对每个 $a:D\to U$，令 $S_a$ 为 $\mathcal D$ 中各 $b:D'\to D$ 使 $ab\in R$ 的筛。$a^*R$ 覆盖，且它的每条箭头限制到源对象的 $\mathcal D$ 覆盖成员后，均落在 $\langle S_a\rangle_{\mathcal C}$ 中。所以由局部传递，$S_a$ 覆盖 $D$。对 $b\in S_a$，取 $\chi(ab)\in F_G(D')$ 在 $\operatorname{id}_{D'}$ 上的值。在 $S_a$ 上这些值匹配，故在 $G(D)$ 中唯一粘成 $s_a$。对 $c:D'\to D$ 属于 $\mathcal D$，有 $S_{ac}=c^*S_a$ 在 $\mathcal D$ 中成立，限制 $s_a|_c$ 与 $s_{ac}$ 在这个覆盖筛上的值相同，故相等。这说明 $(s_a)$ 属于 $F_G(U)$。

若 $g:W\to U$ 在 $R$ 中，对每个 $d:D\to W$，复合 $gd$ 在 $R$ 中。此时 $S_{gd}$ 含恒等箭头，故 $s_{gd}$ 就是 $\chi(gd)$ 在该恒等箭头上的值，也就是 $\chi(g)$ 的 $d$ 分量。于是新截面恢复了原匹配族。唯一性也由每个 $S_a$ 上粘合的唯一性给出。因此 $F_G$ 是层。

最后，从 $\mathcal C$ 上的 $F$ 出发，限制后再按 $F_G$ 构造，可将 $F(U)$ 映到对所有 $D\to U$ 的限制族。这些箭头生成覆盖筛，因为其中包含一个指定的 $\mathcal D$ 覆盖。给定一个相容族，第一段相同的共同细化论证使它唯一延拓成生成筛上的匹配族，进而唯一粘合到 $F(U)$。另一向的复合由 $s_{\operatorname{id}_U}$ 恢复 $G(U)$。所有映射按限制与后复合定义，因而自然，两种构造给出等价。$\square$

取开集范畴及一个开集基组成的全子范畴，每个开集被基开集覆盖。定理说明基上的粘合条件足以恢复整个空间上的层，即使两个基开集的交只可用更小的基开集覆盖。也可在紧 Hausdorff 站点上取极不连通空间的全子范畴。《点集拓扑》第 14 章由正则开代数的 Stone 空间构造了 Gleason 覆盖，给出任一紧 Hausdorff 空间 $X$ 所需的极不连通紧 Hausdorff 满射。将空间取在对幂集封闭的固定宇宙中，该正则开代数及其 Stone 空间仍在同一宇宙内。这个满射就是所需的单个覆盖成员，故可用该全子范畴检验和恢复层。 [《凝聚数学讲义》卷一附录 J，定理 J.9](https://github.com/glenzli/curio/blob/0decbf8/books/condensed-mathematics/volume-1/J_regular_open_and_gleason_cover_details.md) · [Stacks Project，引理 5.26.9](https://stacks.math.columbia.edu/tag/090D)

## 练习

<div data-mb-exercise="sh-12-1">

**练习 12.1.** 对第 12.1 节的三点集满射，计算 Čech 神经第 $2$ 层的大小，并描出三项在 $a,b$ 之间交替时三条面映射的值。

</div>

<div data-mb-exercise="sh-12-2">

**练习 12.2.** 用闭方形 $[0,1]^2$ 沿对边识别得到环面。写出一个连续映射从闭方形下降到环面的条件，并具体检验 $h(x,y)=\cos(2\pi x)+\cos(2\pi y)$。

</div>

<div data-mb-exercise="sh-12-3">

**练习 12.3.** 取离散空间 $X$，以单点开集与空集为基。用定理 12.3 的延拓公式，直接写出一个层在任意开集上的取值和限制。

</div>

[本章解答](SOLUTIONS.md#第十二章解答)
