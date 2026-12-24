# 第三十九章　滤过边界矩阵中一对生成元能否直接消去

持久模型的链复形可能包含许多最终相消的生成元。然而，普通链消元只关心最终同调，直接消去早出生而晚死亡的生成元会丢掉一根条带。本章先建立一个任意非零边界主元的精确链收缩公式，再找出它什么时候与原滤过完全相容、什么时候只能消掉一个已知长度的区间。

## 39.1 一个边界主元给出的链收缩

设 $(C_*,\partial)$ 是系数域 $\mathbf k$ 上的有限维分次链复形，选定齐次基。记在 $p$ 次的基向量为 $\alpha$、在 $p+1$ 次的基向量为 $\beta$，假设 $\partial\beta$ 中 $\alpha$ 的系数 $c\in\mathbf k$ 非零。这里 $\alpha,\beta$ 是任意选中的非零主元，不需要预先执行[第 31 章](31_filtered_chain_normal_form_and_synchronous_products.md)的完整滤过正规形。

定义增加一次链次数的线性算子 $h$：

$$
h(\alpha)=c^{-1}\beta,\qquad h(e)=0\quad(e\ne\alpha).
$$

显然 $h^2=0$，而 $h\partial h=h$，因为只有 $\alpha$ 处需核对一次，$h\partial(c^{-1}\beta)=c^{-1}\beta$。设

$$
P=I-\partial h-h\partial .
\tag{39.1}
$$

由 $\partial^2=h^2=0$ 与 $h\partial h=h$，计算

$$
(\partial h+h\partial)^2=\partial h+h\partial.
$$

所以 $P^2=P$，且 $P\partial=\partial P$。于是 $K=\operatorname{im}P$ 为子链复形，包含 $i:K\hookrightarrow C$ 与投影 $P:C\to K$ 满足

$$
Pi=I_K,\qquad I_C-iP=\partial h+h\partial
\tag{39.2}
$$

（第二式把 $P$ 视作取值于 $K$ 再包含回 $C$）。因此 $K$ 与 $C$ 链同伦等价，但这一结论暂时没有任何滤过含义。

$P\beta=0$，$P\alpha=\alpha-c^{-1}\partial\beta$，其 $\alpha$ 项恰取消。对于其余基元 $e$，$Pe=e-c^{-1}[\alpha](\partial e)\beta$，其中 $[\alpha](w)$ 表示向量 $w$ 的 $\alpha$ 坐标（不在相应次数则为零）。所以 $Pe$ 对 $e\ne\alpha,\beta$ 彼此线性无关（看删去两坐标后的系数即可），并且张成 $K$，因为 $P\alpha$ 已是其余低次向量的组合。

## 39.2 在删去的两个位置上，边界矩阵怎样改变

令 $R$ 是原基去掉 $\alpha,\beta$ 后张成的分次线性空间，$\pi:C\to R$ 为遗忘这两个坐标的投影（未必是链映射）。由上节，$j:R\to K,\ j(e)=Pe$ 为线性同构，逆为 $\pi|_K$。将 $K$ 的微分搬到 $R$ 上得

$$
\boxed{
\partial_R e=\pi\left(\partial e
-c^{-1}[\alpha](\partial e)\partial\beta\right)
\qquad(e\ne\alpha,\beta).
}
\tag{39.3}
$$

事实上，$\partial j(e)=\partial(e-h\partial e)=\partial e-\partial h\partial e$，投影即得上式。只要知道其与真正子链复形 $K$ 的同构，便已证明 $\partial_R^2=0$，无需另行猜测每个改写后的边界是不是闭合。

矩阵上，这就是用 $\beta$ 的边界列消去其他同次列的 $\alpha$ 项，然后删去 $\alpha$ 的行及 $\beta$ 的列，并在全分次复形中移除这两个基向量。若基元属于相邻次数，不能只改一张边界矩阵却在其他边界矩阵中保留已移除的坐标；(39.3) 同时给出了所有次数的处理规则。

这一做法允许把链代表提升回原链空间：给 $R$ 中的一个循环 $z$，用 $jz=Pz$ 提升（视 $z$ 为原剩余坐标的组合）；它在原链复形中仍为循环。给原链循环，则用 $\pi P$ 将其投影。不记录对应的链映射虽然可能得到正确最终 Betti 数，却不便往原几何模型中找代表。

## 39.3 零时间差主元可以完全消去

现在给每个原基元赋出生时间 $\ell(e)$，令 $C_t$ 为所有 $\ell(e)\le t$ 的基元张成的子链复形。由于 $\partial\beta$ 中含 $\alpha$，必有 $\ell(\alpha)\le\ell(\beta)$。当二者生于同一个时刻，即

$$
\ell(\alpha)=\ell(\beta),
$$

$h$ 保持滤过（每个 $C_t$ 映入 $C_t$），因此 $\partial h+h\partial$ 与 $P$ 都保持滤过。给 $K$ 赋其从 $C$ 继承的滤过 $K_t=K\cap C_t$，(39.2) 的包含、投影和同伦在每个时刻都成立。于是自然地关于 $t$ 有

$$
H_*(K_t)\cong H_*(C_t).
$$

由这些链映射为固定算子的限制，它们与所有阈值增大的结构映射相容；故不仅逐时 Betti 数相同，整个持久模也同构。

与此同时 $j(e)=Pe$ 不增加出生时间，且它的原 $e$ 坐标为一，故其出生时间恰是原 $\ell(e)$。更强地，$\pi$ 保持坐标滤过，而 $j$ 保持滤过，所以 $R$ 的剩余原基的坐标滤过与 $K_t$ 完全对应。这意味着可以直接删去零间隔的两个基元、更新边界并沿用其余基元的原出生时刻，无须再构造新的滤过。

这与第 31 章中同一时刻出生和死亡的空区间相符。若重复消去这种零时间差主元，经过有限次后不再有同时间的非零边界主元；每一步都给持久链同伦等价，故所有条带及结构映射保持不变。

## 39.4 某些正时间间隔主元也有精确的分块解释

一般有 $\ell(\alpha)=a< b=\ell(\beta)$，$h$ 不再保持滤过。但如果主元还满足两个附加条件：

1. $\partial\beta$ 中所有基元的时间 $ \le a$；
2. 除 $\beta$ 之外，凡 $\partial e$ 中 $\alpha$ 系数非零的基元 $e$，都有 $\ell(e)\ge b$；

则 $P$ 仍保持滤过：$P\alpha=\alpha-c^{-1}\partial\beta$ 不会加晚项，而其他 $Pe$ 中至多添加不晚于 $e$ 的 $\beta$，$P\beta=0$。因此 $I-P$ 也保持滤过，且

$$
C=K\oplus \operatorname{span}\{\partial\beta,\beta\}
\tag{39.4}
$$

作为滤过链复形直接分块：两个互补投影均保持滤过，第二个子空间是 $\operatorname{im}(I-P)$（由 $I-P=\partial h+h\partial$ 的值域包含此二维空间，且它在两向量上为恒等）。其中 $\partial\beta$ 恰在 $a$ 出生（$\alpha$ 系数非零、其他成分不晚于 $a$），$\beta$ 在 $b$ 出生，微分 $\partial\beta$ 即另一基元。这块在 $p$ 次产生一根区间 $[a,b)$，没有其他条带。

故在这些条件下删除正时间差的一对基元，只会恰去掉一根已知条带，并保留剩余条带；如把被去掉的区间另行记录，仍能得到完整原持久图。附加条件非常重要：若 $\partial\beta$ 含有比 $a$ 晚的其他成分，它可能实际代表另一个出生时刻；若有早于 $b$ 的其他边界列需要用 $\beta$ 消元，改写后的边界还可能不再保持坐标滤过。下一章说明不具这些精确条件时，怎样仍获得一个有界误差的合法约化。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 从 $h^2=0$、$h\partial h=h$、$\partial^2=0$ 证明 $P^2=P$、$P\partial=\partial P$、$Ph=hP=0$。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 在 $\mathbf k=\mathbb Q$ 上令 $\alpha,u$ 为低次基元，$\beta,v$ 为高次基元，且 $\partial\beta=2\alpha+u,\partial v=3\alpha-u$，所有低次边界零。出生时间依次为 $2,1,2,3$。消去 $(\alpha,\beta)$，求约化边界及原、约化条形码。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 令 $\ell(u)=0,\ell(\alpha)=1,\ell(\beta)=4,\ell(v)=5$，$\partial\beta=\alpha+u,\partial v=\alpha$。检查 39.4 的条件，并求约化和原复形的全部条带。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 设 $z$ 为约化复形 $R$ 中的循环。证明 $jz$ 是原复形中的循环；若 $z$ 是边界，其提升也是边界。结合 $\pi P$，解释为何所得链映射互逆至同伦。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 若给有限滤过链复形连续实施若干次零时间差消元，证明持久秩 $\operatorname{rank}(H_p(C_s)\to H_p(C_t))$ 对任意 $s\le t$ 始终保持不变。是否意味着每种消元次序得到同一张约化边界矩阵？

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
