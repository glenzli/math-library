# 第五十九章　测度完备化与完备因子的乘积

测度为零的集合，其任意子集理应可以视为零测集；不过一个测度空间原来的可测集合族未必包含这些子集。完备化正是为了填补这一缺口。需要仔细区分的是，对两个因子空间分别作完备化再取乘积，与对整个乘积作完备化，并不是直接得到同一个可测集合族。本章将说明如何比较它们及其测度。

## 59.1 完备化的具体构造

设 $(X,\mathcal A,\mu)$ 是测度空间。若每个 $\mathcal A$ 中零测集的任意子集仍在 $\mathcal A$ 内，则称它完备。记对称差为 $A\triangle B=(A\setminus B)\cup(B\setminus A)$。定义

$$
\overline{\mathcal A}=\{E\subset X:\text{存在 }A,N\in\mathcal A,\ \mu(N)=0,\ E\triangle A\subset N\}.
$$

它包含 $\mathcal A$，对取补封闭（因为 $E^c\triangle A^c=E\triangle A$），对可数并封闭（对应对称差包含于各差的并，而可数个可测零集的并仍为零）。故它为 $\sigma$ 代数。

对每个 $E$ 选取上述 $A$，定义 $\bar\mu(E)=\mu(A)$。如果也有另一选择 $B$，则 $A\triangle B$ 包含于两个可测零集的并，从 $\mu(A\setminus B)=\mu(B\setminus A)=0$ 得 $\mu(A)=\mu(B)$，即便该值无穷也成立。因此定义无歧义。

若 $E_i$ 两两不交，选取其代表 $A_i$ 和零集 $N_i$，将 $A_i$ 改为 $A_i\setminus\bigcup_j N_j$，便成为两两不交的原可测集，测度不变，且各自与 $E_i$ 的对称差仍位于原可测零集的并内。由原测度的可数可加性得 $\bar\mu$ 的可数可加性。若 $\bar\mu(E)=0$，则 $E\subset A\cup N$，后者为原可测零集，故其任意子集属于 $\overline{\mathcal A}$ 且测度为零。这样得到一个完备测度空间。

## 59.2 最小性与可测夹层

完备化也可写成夹层形式：

$$
E\in\overline{\mathcal A}\quad\Longleftrightarrow\quad
\exists A_-,A_+\in\mathcal A:
A_-\subset E\subset A_+,\ \mu(A_+\setminus A_-)=0.
$$

由对称差条件，可取 $A_-=A\setminus N$、$A_+=A\cup N$；反向则以 $A_-$ 为代表、$A_+\setminus A_-$ 作零集。任何扩张原测度的完备测度空间，都必须包含此夹层间的所有集合，因为它们与原集合只相差原零集的子集。因此这项构造是最小的完备扩张，且在该最小域上测度值由原测度唯一决定。

注意不能把一个处于未知测度的任意集合加入完备化；新增集合的资格正是能由原可测零集控制其差异。

## 59.3 乘积与完备化的次序

设 $(X,\mathcal A,\mu)$、$(Y,\mathcal B,\nu)$ 均为 $\sigma$ 有限测度空间。按 [第七章](07_product_measures_and_tonelli.md)，令 $\lambda=\mu\otimes\nu$ 为原乘积测度。在其完备化 $\overline{\mathcal A\otimes\mathcal B}$ 中，对 $A'\in\overline{\mathcal A},B'\in\overline{\mathcal B}$ 可选原可测代表 $A,B$ 及零集 $N\in\mathcal A,M\in\mathcal B$，满足

$$
(A'\times B')\triangle(A\times B)\subset(N\times Y)\cup (X\times M).
$$

右侧是乘积可测零集：例如用 $Y$ 的可数有限测度覆盖拆开 $N\times Y$，每个矩形测度为零，再用可数次可加性或次可加性；另一项同理。因此 $A'\times B'$ 属于乘积完备化，且其测度为 $\bar\mu(A')\bar\nu(B')$，约定 $0\cdot\infty=0$。于是

$$
\mathcal A\otimes\mathcal B
\subset\overline{\mathcal A}\otimes\overline{\mathcal B}
\subset\overline{\mathcal A\otimes\mathcal B}.
$$

原乘积测度的完备化在中间集合族上仍是测度，并与完备因子的乘积测度在所有矩形上相同。因为有限测度矩形可以可数覆盖全空间，乘积测度的唯一性保证两者在中间集合族上相同。由这些包含关系与完备化最小性，进一步完备化中间集合族，恰得到原乘积的完备化；两种测度也一致。这个结论说的是最后再完备化后的相等，而不是中间两族已必相等。

## 59.4 为什么完备因子的乘积未必完备

令 $\mathcal L$ 为 $[0,1]$ 上的 Lebesgue 可测集族。选取一个非 Lebesgue 可测的集合 $S\subset[0,1]$。集合

$$
E=\{0\}\times S
$$

是乘积可测零集 $\{0\}\times[0,1]$ 的子集，因此属于 $\overline{\mathcal L\otimes\mathcal L}$。但是 $E$ 不属于 $\mathcal L\otimes\mathcal L$。理由是任何乘积可测集的固定横坐标截面都属于 $\mathcal L$：该性质对矩形成立，且在取补及可数并时保持，故传到它们生成的 $\sigma$ 代数。这里 $E_0=S$ 不可测，矛盾。

这个例子说明即使两个因子分别完备，乘积再次完备化也可能真正增加集合，同时也警示我们：完备乘积上的函数仍可以使用 Fubini 定理，但不能未经说明就断言每个截面可测。下一章将给出精确的几乎处处结论。

## 59.5 习题

<div data-mb-exercise="ch59-ex01">

证明对称差形式与夹层形式等价，并用夹层说明任意完备扩张在该新增集合上的测度必须是多少。

</div>

<div data-mb-exercise="ch59-ex02">

设 $E_i$ 为完备化后两两不交的可测集。严格说明如何选择原域内两两不交的代表 $A_i$，然后证明新增测度可数可加。

</div>

<div data-mb-exercise="ch59-ex03">

若 $N\in\mathcal A,\ \mu(N)=0$ 且 $\nu(Y)=\infty$，在 $\sigma$ 有限条件下证明 $(\mu\otimes\nu)(N\times Y)=0$，不要直接把无穷与零相乘作为理由。

</div>

<div data-mb-exercise="ch59-ex04">

证明 $\overline{\mathcal A}\otimes\overline{\mathcal B}$ 上的乘积测度与原乘积完备化的限制一致，说明为什么矩形上的一致性不必重新验证每个可测集。

</div>

<div data-mb-exercise="ch59-ex05">

在 $[0,1]^2$ 的 Lebesgue 完备乘积中，给出一个零测集的子集不属于 $\mathcal L\otimes\mathcal L$ 的例子，并明确这里使用的是哪一个截面。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
