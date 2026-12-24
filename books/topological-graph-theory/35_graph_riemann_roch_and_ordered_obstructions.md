# 第三十五章　图的 Riemann–Roch：把两种发筹障碍配成一对

判断一张筹码账本是否能变有效，是「至少能办成一次」的问题。除子的秩要求更强：无论指定扣走哪几枚筹码，剩下的账本仍能变有效。上一章的着火顺序为失败的账本给出一个标准上界；将顺序倒过来，这个障碍会变为典范除子的互补项。正因两个方向共有同一组障碍，秩的差最后只剩总度数和图的独立圈数。

仍设 $G$ 有限、连通、无自环，允许重边。令 $g=|E|-|V|+1$，典范除子 $K$ 定义为 $K(v)=\deg_G(v)-2$，故 $\deg K=2g-2$。记 $D$ 有效可达，若它与某一有效除子线性等价。

## 35.1 用全序制造无法变有效的除子

给定一个全序 $\prec$，定义

$$
    \nu_\prec(v)=\sum_{w\prec v}a_{vw}-1.
$$

每条边恰贡献到较后端点一次，所以 $\deg\nu_\prec=g-1$。令 $\mathcal N$ 由所有 $\nu_\prec$ 及其线性等价代表组成。

**引理。** $\mathcal N$ 中的除子都不是有效可达。若 $D$ 不是有效可达，则存在 $\nu\in\mathcal N$ 使 $D\le\nu$（逐坐标）。且 $\nu\mapsto K-\nu$ 将 $\mathcal N$ 双射到自身。

**证明。** 对任意整数 $f$，取 $f$ 的最大点中按 $\prec$ 最早的点 $v$。其前方点都不是最大点，因此从 $v$ 连到它们的每条边对 $(Lf)(v)$ 至少贡献一；其余项都非负。得 $(\nu_\prec-Lf)(v)\le-1$，故不可能全非负。

反过来对 $D$ 取[根约化代表](34_graph_divisors_and_root_reduced_representatives.md) $D'=D-Lf$。不是有效可达就有 $D'(q)<0$。用上一章的着火顺序，在每个非根处 $D'(v)$ 都严格小于它连到先前点的边数，即 $D'(v)\le\nu_\prec(v)$；第一个点 $q$ 也满足 $D'(q)\le-1=\nu_\prec(q)$。故 $D\le\nu_\prec+Lf\in\mathcal N$。最后将顺序倒过来，一条与 $v$ 相接的边恰在两次计算中被记一次，故 $\nu_\prec+\nu_{\rm rev}=K$。反射也只把主除子差取负，所以保持 $\mathcal N$，且是双射。

## 35.2 让有效性失败，需要最少扣多少

定义 $r(D)=-1$ 若 $D$ 不是有效可达；否则 $r(D)$ 是最大的 $r\ge0$，使对每份有效除子 $E$、只要 $\deg E=r$，$D-E$ 都是有效可达。等价地，$r(D)+1$ 是使 $D-E$ 不是有效可达的有效 $E$ 的最小度数。因为一旦某个 $E$ 可以使其失败，再多扣任意有效筹码仍失败（否则加回这些筹码可使原扣除有效可达）；而扣过总度数一定失败。令 $\deg^+(F)=\sum_v\max(F(v),0)$。

**命题（障碍最小式）。** 有

$$
                  r(D)+1=\min_{\nu\in\mathcal N}\deg^+(D-\nu).
$$

**证明。** 固定任一 $\nu\in\mathcal N$，在每点扣除 $\max(D(v)-\nu(v),0)$ 得 $D-E\le\nu$。如果 $D-E$ 仍有效可达，加上有效的差 $\nu-(D-E)$ 会让 $\nu$ 也变成有效可达，矛盾。于是此扣法给 $r(D)+1\le\deg^+(D-\nu)$。反过来取一个度数最小的失败扣除 $E$，引理给 $\nu\in\mathcal N$ 满足 $D-E\le\nu$，所以 $(D-\nu)^+\le E$，得 $\deg^+(D-\nu)\le r(D)+1$。两边夹住即得最小式。

## 35.3 反射后相减只剩一个常数

**定理（Baker–Norine 图 Riemann–Roch）。** 对任意图除子 $D$，

$$
                   r(D)-r(K-D)=\deg D+1-g .
$$

**证明。** 对 $K-D$ 应用最小式，并在取最小的集合里使用 $\nu\leftrightarrow K-\nu$，得到

$$
 r(D)+1=\min_{\nu\in\mathcal N}\deg^+(D-\nu),\qquad
 r(K-D)+1=\min_{\nu\in\mathcal N}\deg^+(\nu-D).
$$

对每一个 $\nu$，两个被最小化的项的差都是

$$
 \deg^+(D-\nu)-\deg^+(\nu-D)=\deg(D-\nu)=\deg D+1-g.
$$

因这个差与 $\nu$ 的选择无关，取最小不会改变这项差，结论成立。

例如 $\deg D>2g-2$ 时，$K-D$ 总度数为负，不是有效可达，所以 $r(D)=\deg D-g$。这里的反射在障碍集合上完成，不是任意在某张筹码配置中把每个数变为其负数。

## 习题

<div data-mb-exercise="ch35-ex01">

在三角形上取顺序 $q\prec a\prec b$，列出 $\nu_\prec$、逆序的 $\nu$ 和典范除子 $K$。核对两份障碍之和。

</div>

<div data-mb-exercise="ch35-ex02">

在两个顶点间连三条边，取 $D=(1,1)$ 与 $D'=(2,0)$。先算秩 $r(D),r(D')$，再用 $K-D'$ 的根约化核对 Riemann–Roch。

</div>

<div data-mb-exercise="ch35-ex03">

对树上的任意除子给出秩的完整公式，并说明负总度数情形。

</div>

<div data-mb-exercise="ch35-ex04">

在四圈 $q,a,b,c,q$ 上，先说明任一度数为一的除子有哪些秩，再判定 $D=[q]-[a]$ 的秩。提示：让 $q$ 发一次，再找着火顺序。

</div>

<div data-mb-exercise="ch35-ex05">

证明若 $\deg D\ge2g-1$，则 $r(D)=\deg D-g$。若 $g\ge1$，再算 $r(K)$。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
