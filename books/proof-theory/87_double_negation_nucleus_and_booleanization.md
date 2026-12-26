# 第八十七章　双重否定究竟把哪些直觉主义真值压成了布尔真值

上一章的命题 Glivenko 定理说明，包住一整个经典定理的双重否定，能把它重新解释成直觉主义定理。现在从真值代数里看这项操作：哪些真值被固定、哪些会被压在一起？如果固定点本身组成某个布尔代数，原先的合取、析取、蕴涵又怎样搬过去？本章严格建立这个构造，而不是把直觉主义代数原样称作布尔代数。

## 87.1 从剩余关系得到双否定闭包

取任意 Heyting 代数 $H$，即具有底、顶 $0,1$ 的分配格，配有满足以下伴随关系的蕴涵：
$$
z\le (x\to y)\quad\Longleftrightarrow\quad z\land x\le y.
$$
由这个等价定义 $\neg x=x\to0$。因此 $z\le\neg x$ 当且仅当 $z\land x=0$，特别是 $x\land\neg x=0$。若 $x\le y$，则 $\neg y\le\neg x$，因为与 $y$ 交为零的元素和更小的 $x$ 交也为零。

定义 $j(x)=\neg\neg x$。

**命题 87.1（双否定是保持有限交的闭包）。** $j:H\to H$ 具有以下性质：单调，$x\le j(x)$，$j(j(x))=j(x)$，并且
$$
j(x\land y)=j(x)\land j(y),\qquad j(0)=0,\qquad j(1)=1.
$$

**证明。** 由否定的反序性，二次否定单调。由于 $x\land\neg x=0$，剩余关系给 $x\le\neg\neg x=j(x)$。对它使用反序性可得 $\neg\neg\neg x\le\neg x$；另一方面将 $z\le j(z)$ 用于 $z=\neg x$，得到反向不等式。因此三重否定等于单重否定，再否定一次得 $j(j(x))=j(x)$。底和顶的式子由 $\neg0=1,\neg1=0$ 立即得到。

保交等式的一边由单调性给出：$j(x\land y)\le j(x)\land j(y)$。为证反向，令 $u=\neg(x\land y)$。有 $u\land x\land y=0$，所以 $u\land x\le\neg y$。因 $\neg y\land j(y)=0$，得到 $u\land j(y)\land x=0$。故 $u\land j(y)\le\neg x$，再与 $j(x)$ 取交得
$$
u\land j(y)\land j(x)=0.
$$
按剩余关系，这正表示 $j(x)\land j(y)\le\neg u=j(x\land y)$。至此等式成立。

一般称一个单调、扩张、幂等且保持二元交的闭包为**核**（nucleus）。双否定是其中还保持底值的特例。此处的保底性已单独核对；仅凭核的定义不能把其他任意核的底值也设为零。

## 87.2 固定点应当换一种并运算

令
$$
H_j=\{x\in H:j(x)=x\}.
$$
这些元素称为正则元素。在此集合上继续取原来的序，定义
$$
x\land_j y=x\land y,\qquad
x\lor_j y=j(x\lor y).
$$
底、顶仍用原来的 $0,1$。交封闭由命题 87.1 保证，并的封闭由幂等性保证。$x\lor_j y$ 是正则元素中的最小上界：它由扩张性大于等于 $x,y$；若正则 $z$ 同时大于等于 $x,y$，则 $x\lor y\le z$，单调性给 $j(x\lor y)\le j(z)=z$。

**定理 87.2（正则元素的布尔代数）。** $H_j$ 在上述格运算下构成布尔代数，其补为原来的 $\neg x$。

**证明。** 正则元素的交是原格的最大下界，新的并是正则子集的最小上界，所以确为格。对正则 $x,y,z$，利用保交性与原格的分配律计算
$$
\begin{aligned}
x\land_j(y\lor_j z)
&=j(x)\land j(y\lor z)\\
&=j(x\land(y\lor z))\\
&=j((x\land y)\lor(x\land z))\\
&=(x\land_j y)\lor_j(x\land_j z).
\end{aligned}
$$
这条交对并的分配律在格中亦推出其对偶：直接把 $(x\lor_j y)\land_j(x\lor_j z)$ 展开成 $x\lor_j(y\land_j z)$ 即可，故为分配格。

又因三重否定等于单重否定，$\neg x$ 总是正则。$x\land_j\neg x=x\land\neg x=0$。若 $t$ 与 $x\lor\neg x$ 交为零，则 $t$ 与 $x$、$\neg x$ 分别交为零，故 $t\le\neg x$ 且 $t\le j(x)$。这两界的交为零，所以 $t=0$。取 $t=\neg(x\lor\neg x)$ 得该否定等于零，于是
$$
x\lor_j\neg x=j(x\lor\neg x)=\neg0=1.
$$
每个元素都有补，且已证分配性，因此 $H_j$ 是布尔代数。原来的 $x\lor y$ 未必正则，所以这里的并必须使用 $j$ 修正。这也正是排中句有时只能在双否定后才到顶的代数原因。

## 87.3 蕴涵也有严格的搬运公式

**命题 87.3（蕴涵与正则化交换）。** 对任意 $a,b\in H$，
$$
j(a\to b)=j(a)\to j(b).
$$
右侧用原来的 Heyting 蕴涵；特别地，若其后件正则，则该蕴涵的结果也是正则元素。

**证明。** 先证后件正则的情形。设 $c=j(c)$ 且 $h=a\to c$，则 $h\land a\le c$。命题 87.1 给 $j(h)\land j(a)\le j(c)=c$。又 $a\le j(a)$，故 $j(h)\land a\le c$，由剩余关系得 $j(h)\le a\to c=h$。扩张性给反向，故 $h$ 正则。

对一般 $a,b$，由 $a\land(a\to b)\le b$ 及保交性得
$$
j(a)\land j(a\to b)\le j(b),
$$
所以 $j(a\to b)\le j(a)\to j(b)$。

反向，先注意 $\neg a\le a\to b$ 与 $b\le a\to b$：前一不等式来自 $\neg a\land a=0\le b$，后一来自 $b\land a\le b$。对两式否定得到
$$
\neg(a\to b)\le j(a),\qquad \neg(a\to b)\le\neg b.
$$
令 $h=j(a)\to j(b)$、$u=\neg(a\to b)$，则 $h\land u\le h\land j(a)\le j(b)$，且 $h\land u\le u\le\neg b$，二者合起来给 $h\land u=0$。剩余关系遂给 $h\le\neg u=j(a\to b)$，正是缺少的反向不等式。

对正则 $x,y$ 而言，$x\to y$ 因后件正则仍在 $H_j$ 内。它在原格中的伴随关系限制到正则元素后不变，故为 $H_j$ 的蕴涵。在布尔代数中这个蕴涵也等于 $\neg x\lor_j y$：若 $z\land_j x\le y$，则 $z=(z\land_j x)\lor_j(z\land_j\neg x)\le y\lor_j\neg x$；反向由分配律和补的性质立即成立。

**推论 87.4（正则化把任意 Heyting 赋值搬到布尔赋值）。** $j:H\to H_j$ 保常量、合取、析取及蕴涵。因而给任意命题公式的 Heyting 赋值 $v$，对字母改赋 $p\mapsto j(v(p))$，以 $v_j$ 表示在 $H_j$ 中的延拓，则
$$
v_j(D)=j(v(D)).
$$

**证明。** 底顶与合取由命题 87.1，蕴涵由命题 87.3。对析取，$a\lor b\le j(a)\lor j(b)$ 给 $j(a\lor b)\le j(j(a)\lor j(b))$；而两边 $j(a),j(b)$ 都不超过 $j(a\lor b)$，再取一次 $j$ 并利用幂等性可得反向。因而 $j(a\lor b)=j(a)\lor_j j(b)$。各联结词均交换后，对任意有限公式树归纳得到赋值等式。

特别地，每个经典命题重言式在布尔代数 $H_j$ 中取顶值。为看清这一点，令 $e_\sigma$ 是按二值赋值 $\sigma$ 对全部相关字母分别取其值或其补，再将所得值相交；无字母时空交为一。因每个字母值与其补的并为一，由有限分配律有 $\bigvee_\sigma e_\sigma=1$（所有运算在布尔代数内）。对任意公式 $F$，归纳可得：若 $\sigma(F)=1$，则 $e_\sigma\land v_j(F)=e_\sigma$，否则交为零。对字母和交、并由构造及分配律直接成立；对补，使用 $e=(e\land x)\lor(e\land\neg x)$ 及两个分量不相交，可从相交结果为零或 $e$ 得到补的相交结果恰相反；蕴涵由 $\neg x\lor_j y$ 的等式覆盖。故若 $D$ 是重言式，每个 $e_\sigma$ 都小于等于 $v_j(D)$，取并得到 $v_j(D)=1$。由赋值等式即 $j(v(D))=1$。这表示 $v(\neg\neg D)$ 取顶值，不表示 $v(D)$ 本身取顶值。譬如第八十五章三值链的中间值 $a$ 满足 $\neg a=0,j(a)=1$；排中句在 $a$ 处得 $a$，只有正则化后才成为一。这一代数观察与命题 Glivenko 定理吻合，也解释了为何双重否定消去在一般 Heyting 代数里不成立。

## 习题

[查看本章题解](SOLUTIONS.md#第八十七章)

<div data-mb-exercise="ch87-ex01">

**练习 87.1。** 在三值 Gödel 链 $H=\{0<a<1\}$ 中计算 $j(0),j(a),j(1)$ 及 $H_j$。对 $x=a$ 计算 $x\lor\neg x$ 与 $j(x\lor\neg x)$，说明区别。

</div>

<div data-mb-exercise="ch87-ex02">

**练习 87.2。** 在根 $r$ 与两个不可比叶子 $u,w$ 的三世界偏序上，取上闭集构成的 Heyting 代数（交为普通交，并为普通并，蕴涵 $U\to V=\{x:\text{每个 }y\ge x\text{ 若 }y\in U\text{ 则 }y\in V\}$）。列出全部上闭集及其双重否定，说明为何正则并与普通并可能不同。

</div>

<div data-mb-exercise="ch87-ex03">

**练习 87.3。** 若 $c$ 是正则元素，证明 $a\to c=j(a)\to c$。用剩余关系和保交性完成证明，不把 $a=j(a)$ 当作前提。

</div>

<div data-mb-exercise="ch87-ex04">

**练习 87.4。** 对任意 $a\in H$，证明 $\neg(\neg\neg a)=\neg a$，再证明 $j(a\lor\neg a)=1$。若原代数已经是布尔代数，说明 $H_j=H$。

</div>

<div data-mb-exercise="ch87-ex05">

**练习 87.5。** 对任意 $a,b$，证明 $\neg(a\to b)=j(a)\land\neg b$。再由否定这一等式给出 $j(a\to b)=j(a)\to j(b)$ 的另一路推导。

</div>
