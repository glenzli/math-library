# 第五十九章　测度完备化与完备因子的乘积

若测度空间的可测集族包含所有可测零集的任意子集，即称为完备。完备化将这些子集加入原 σ 代数，同时保持原测度。对于乘积空间，先对各因子完备化再取乘积，与先取乘积再完备化，所得集合族未必相同；本章建立二者的包含关系与测度一致性。

## 59.1 完备化的具体构造

设 $(X,\mathcal A,\mu)$ 是测度空间。若每个 $\mathcal A$ 中零测集的任意子集仍在 $\mathcal A$ 内，则称它完备。记对称差为 $A\triangle B=(A\setminus B)\cup(B\setminus A)$。定义

$$
\overline{\mathcal A}=\{E\subset X:\text{存在 }A,N\in\mathcal A,\ \mu(N)=0,\ E\triangle A\subset N\}.
$$

它包含 $\mathcal A$，对取补封闭（因为 $E^c\triangle A^c=E\triangle A$），对可数并封闭（对应对称差包含于各差的并，而可数个可测零集的并仍为零）。故它为 $\sigma$ 代数。

对每个 $E$ 选取上述 $A$，定义 $\bar\mu(E)=\mu(A)$。若另有一个可测代表 $B$，则 $A\triangle B$ 包含于两个可测零集的并，从 $\mu(A\setminus B)=\mu(B\setminus A)=0$ 得 $\mu(A)=\mu(B)$，该共同值取无穷时结论亦成立。因此测度定义不依赖可测代表的选取。

若 $E_i$ 两两不交，选取其代表 $A_i$ 和零集 $N_i$，将 $A_i$ 替换为 $A_i\setminus\bigcup_j N_j$，即得到两两不交的原可测集，测度不变，且各自与 $E_i$ 的对称差仍位于原可测零集的并内。这些两两不交的原可测代表之并，与 $\bigcup_i E_i$ 的对称差也包含在同一个原可测零集中，故由原测度的可数可加性得 $\bar\mu$ 的可数可加性。若 $\bar\mu(E)=0$，则 $E\subset A\cup N$，后者为原可测零集，故其任意子集属于 $\overline{\mathcal A}$ 且测度为零。故所得扩张测度空间完备。

## 59.2 完备化的夹层表示、最小性与唯一性

完备化也可写成夹层形式：

$$
E\in\overline{\mathcal A}\quad\Longleftrightarrow\quad
\exists A_-,A_+\in\mathcal A:
A_-\subset E\subset A_+,\ \mu(A_+\setminus A_-)=0.
$$

由对称差条件，可取 $A_-=A\setminus N$、$A_+=A\cup N$；反之，以 $A_-$ 为代表、$A_+\setminus A_-$ 为可测零集。任何扩张原测度的完备测度空间，都必须包含所有满足此夹层条件的集合，因为它们与原集合只相差原零集的子集。因此上述构造给出最小的完备扩张，且在该最小域上测度值由原测度唯一决定。

完备化只加入与原可测集合的对称差包含于某个原可测零集的集合，并非任意不可测集合。

## 59.3 乘积与完备化的次序

设 $(X,\mathcal A,\mu)$、$(Y,\mathcal B,\nu)$ 均为 $\sigma$ 有限测度空间。按 [第七章](07_product_measures_and_tonelli.md)，令 $\lambda=\mu\otimes\nu$ 为原乘积测度。在原乘积测度的完备化 $\overline{\mathcal A\otimes\mathcal B}$ 中，对 $A'\in\overline{\mathcal A},B'\in\overline{\mathcal B}$ 可选原可测代表 $A,B$ 及零集 $N\in\mathcal A,M\in\mathcal B$，满足

$$
(A'\times B')\triangle(A\times B)\subset(N\times Y)\cup (X\times M).
$$

右端为原乘积可测零集：例如利用 $Y$ 的有限测度集合的可数覆盖表示 $N\times Y$，每个矩形测度为零，再用可数次可加性；另一个矩形条带同理。因此 $A'\times B'$ 属于乘积完备化，且其测度为 $\bar\mu(A')\bar\nu(B')$，约定 $0\cdot\infty=0$。于是

$$
\mathcal A\otimes\mathcal B
\subset\overline{\mathcal A}\otimes\overline{\mathcal B}
\subset\overline{\mathcal A\otimes\mathcal B}.
$$

原乘积测度的完备化在中间 σ 代数上的限制仍为测度，并与完备因子的乘积测度在全部完备因子可测矩形上相等。因为有限测度矩形可以可数覆盖全空间，乘积测度的唯一性保证两者在中间集合族上相同。进一步完备化中间集合族及其测度。由于原乘积的完备化已完备且扩张中间域，最小性给新完备化包含于原乘积的完备化。反过来，新完备化也扩张原乘积测度且完备，故原乘积的完备化包含于新完备化。两者因而相等，且由夹层表示中测度值的唯一性知两种测度一致。该等式在对中间 σ 代数再次完备化后成立，并不意味着中间 σ 代数已经完备。

## 59.4 完备因子乘积不完备的反例

令 $\mathcal L$ 为 $[0,1]$ 上的 Lebesgue 可测集族。选取一个非 Lebesgue 可测的集合 $S\subset[0,1]$。集合

$$
E=\{0\}\times S
$$

是乘积可测零集 $\{0\}\times[0,1]$ 的子集，因此属于 $\overline{\mathcal L\otimes\mathcal L}$。但是 $E$ 不属于 $\mathcal L\otimes\mathcal L$。这是因为任何原乘积可测集的固定横坐标截面都属于 $\mathcal L$：该性质对矩形成立，且对补集与可数并封闭，因而对它们生成的 $\sigma$ 代数中的所有集合成立。这里 $E_0=S$ 不可测，矛盾。

这个例子说明分别完备化两个因子并不保证其乘积已完备。完备乘积的 Fubini 定理须明确截面可测性的几乎处处条件，不能声称所有截面均可测。下一章将给出精确的几乎处处结论。

## 59.5 习题

<div data-mb-exercise="ch59-ex01">

证明对称差形式与夹层形式等价，并由夹层表示证明任意完备扩张在新增集合上的测度值唯一确定。

</div>

<div data-mb-exercise="ch59-ex02">

设 $E_i$ 为完备化后两两不交的可测集。严格说明如何选择原 σ 代数中两两不交的代表集合 $A_i$，然后证明新增测度可数可加。

</div>

<div data-mb-exercise="ch59-ex03">

若 $N\in\mathcal A,\ \mu(N)=0$ 且 $\nu(Y)=\infty$，在 $\sigma$ 有限条件下证明 $(\mu\otimes\nu)(N\times Y)=0$。利用有限测度的可数覆盖，不直接援引零与无穷的乘积约定。

</div>

<div data-mb-exercise="ch59-ex04">

证明 $\overline{\mathcal A}\otimes\overline{\mathcal B}$ 上的乘积测度与原乘积完备化的限制一致，说明矩形上的一致性为何足以确定整个生成 σ 代数上的测度。

</div>

<div data-mb-exercise="ch59-ex05">

在 $[0,1]^2$ 的 Lebesgue 完备乘积中，构造一个不属于 $\mathcal L\otimes\mathcal L$ 的零测集子集，并明确所用截面。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
