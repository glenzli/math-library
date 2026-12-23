# 第十六章　相对同余与带条件的呈示

在 $\mathbb Z^2$ 上规定 $4x+2y=0$。若只要求商仍是交换群，按通常做法取关系生成的子群就够了。若还要求商无挠，$2(2x+y)=0$ 便必须推出 $2x+y=0$，所以得多识别一些元素。本章构造这个“最少多识别多少”的同余，并把相同的方法用到一般拟簇里的自由代数与呈示。

## 16.1　在一个指定代数类中取商

固定由一组拟恒等式 $\mathcal H$ 定义的拟簇 $\mathscr Q$，并取同签名代数 $\mathbf A$，不要求 $\mathbf A$ 本身属于 $\mathscr Q$。沿用[第二章](02_congruences_and_quotients.md)的同余与商。

**定义 16.1（相对同余）。** 对 $\theta\in\operatorname{Con}(\mathbf A)$，若 $\mathbf A/\theta\in\mathscr Q$，称 $\theta$ 是 $\mathscr Q$-同余。全体相对同余记 $\operatorname{Con}_{\mathscr Q}(\mathbf A)$，按包含关系排序。若 $\mathbf A\in\mathscr Q$，对角关系在其中；反过来也成立。全关系 $A\times A$ 总在其中，因为它的商只有一个元素。

**命题 16.2（交、相对生成）。** 任意族相对同余的交仍为相对同余。给定 $S\subseteq A\times A$，定义
$$
\operatorname{Cg}^{\mathbf A}_{\mathscr Q}(S)
 =\bigcap\{\theta\in\operatorname{Con}_{\mathscr Q}(\mathbf A):S\subseteq\theta\}.
\tag{16.1}
$$
它是包含 $S$ 的最小相对同余。相对同余形成完备格：交是集合交，并是取并集后再用 (16.1) 闭合。

**证明。** 设 $\theta=\bigcap_{i\in I}\theta_i$。原代数到各商的自然映射组成 $h:\mathbf A\to\prod_i\mathbf A/\theta_i$，两元素的积像相同恰当它们在所有 $\theta_i$ 中等价，故 $\ker h=\theta$。第一同构定理给出 $\mathbf A/\theta$ 与这个积的一个子代数同构。由命题 15.2，积及其子代数在 $\mathscr Q$；若 $I=\varnothing$，得到全关系与单元素商。于是任意交封闭，(16.1) 的族也必非空。取包含并集的最小相对同余，正是任意族的最小上界。

等价地，(16.1) 是所有满足 $S\subseteq\ker h$ 的同态 $h:\mathbf A\to\mathbf B\in\mathscr Q$ 的核之交。每个这样的核给出的商同构到 $\mathbf B$ 的子代数，所以是相对同余；反过来每个相对同余都能以其自然商映射实现。这不是对所有同态“选一个最小核”而忽略约束：要先要求指定关系全被识别。

## 16.2　为什么逐轮补前提只需到可数极限

若 $\theta$ 是普通同余，一个拟恒等式在商中是否成立，可直接在 $A$ 上检查。把每个变量赋为 $A$ 中一个代表元；项 $\sigma,\tau$ 在商中同值，当且仅当 $(\sigma^{\mathbf A},\tau^{\mathbf A})$ 在这次赋值下所得的值对属于 $\theta$。而商中每个有限赋值都可这样选代表。因此“$\theta$ 相对”恰当：对 $\mathcal H$ 的每条规则及每次赋值，一旦所有前提的值对都属于 $\theta$，结论的值对也属于 $\theta$。

**定理 16.3（Horn 饱和）。** 令 $\theta_0=\operatorname{Cg}_{\mathbf A}(S)$ 为普通生成同余。给定 $\theta_n$，对 $\mathcal H$ 的全部规则和赋值，记录所有前提已经属于 $\theta_n$ 的结论值对，组成 $D_n$。定义
$$
\theta_{n+1}=\operatorname{Cg}_{\mathbf A}(\theta_n\cup D_n),
\qquad \theta_\omega=\bigcup_{n\ge0}\theta_n.
\tag{16.2}
$$
则 $\theta_\omega=\operatorname{Cg}^{\mathbf A}_{\mathscr Q}(S)$。若 $A$ 有限，则至多发生 $|A|-1$ 次严格扩大，故在有限轮内到达同一闭包；只有在规则与赋值可有效获得时，这个有限步数才意味着可执行求解。

**证明。** 该序列递增，递增并仍是等价关系；验证递移性时，有限个待用值对会同时落在某一级。基本运算都是有限元，验证相容性时也能让全部输入值对同时落在同一级，再在该级同余中得到输出值对。因此 $\theta_\omega$ 为普通同余。若某条规则的赋值使有限项前提都在 $\theta_\omega$ 中，把它们所在的轮次取一个共同上界 $n$（零项前提任选 $n=0$），则结论进入 $D_n\subseteq\theta_{n+1}$，所以 $\theta_\omega$ 为相对同余。

反过来，任何含 $S$ 的相对同余 $\rho$ 都含 $\theta_0$。若含 $\theta_n$，规则闭性使它含所有 $D_n$，因而还含 $\theta_{n+1}$。归纳可知 $\theta_\omega\subseteq\rho$，由最小性得所求等式。有限载体上每次严格扩大同余至少合并两类，初始类别数不超过 $|A|$，故得上界；一旦某一步没有扩大，此后同一规则给不出新识别，过程已经稳定。

**例 16.4（不能只用一轮）。** 取一元运算 $f(i)=\min(i+1,3)$，载体为 $\{0,1,2,3\}$，且 $\mathscr Q$ 由 $f(x)\approx f(y)\Rightarrow x\approx y$ 定义。从空关系开始，普通同余只有相等。第一轮因 $f(2)=f(3)$ 合并 $2,3$，该块已在 $f$ 下封闭，普通同余生成不再合并别点。第二轮因 $f(1)$ 与 $f(2)$ 已等价，将 $1$ 添到这块，仍不涉及 $0$；第三轮再因 $f(0)$ 与 $f(1)$ 已等价而添入 $0$，才达到全关系。这个例子正好取到四点载体的三次严格扩大上界。

另一个后果是，相对同余格是**代数格**。给定非空有向族相对同余，取并时，传递性、有限元运算相容性和每条规则的有限前提仍可放在族中的一个共同上界里核对。所以有向并已相对闭，是格并。若 $F\subseteq A\times A$ 有限，任何包含 $\operatorname{Cg}_{\mathscr Q}^{\mathbf A}(F)$ 的有向并中，某一项已包含全部 $F$，故它已包含生成同余；这样的元素按《序理论与格》第九章的定义是紧元。每个相对同余又是其中有限子集生成的同余所组成的有向并，故由这批紧元生成。相对同余的术语与更深的格性质可参阅 [Kearnes 与 McKenzie 的论文导言](https://math.hawaii.edu/~ralph/Classes/649M/CommThyRelModQuasivarieties-Trans1992.pdf)。

**例 16.5（无挠交换群的饱和子群）。** 对交换群 $A$，同余对应子群 $N$，即 $x\equiv y\iff x-y\in N$。在无挠交换群的拟簇内，最小相对同余对应
$$
\operatorname{sat}(N)=\{a\in A:\text{存在整数 }n\ge1,\ na\in N\}.
$$
这是子群，因为若 $na,mb\in N$，则 $mn(a-b)\in N$；它包含 $N$。若 $ka\in\operatorname{sat}(N)$，再乘适当正整数就得 $a\in\operatorname{sat}(N)$，所以商无挠。任何包含 $N$ 且商无挠的子群必须含这些 $a$，因为 $na\in N$ 蕴含商中 $n[a]=0$，故 $[a]=0$。开头的 $N=\mathbb Z(4,2)$ 因而变成 $\mathbb Z(2,1)$：若 $n(a,b)=k(4,2)$，由 $na=2nb$ 得 $a=2b$；反向只需乘 $2$。所以这里一般同余与相对同余的生成结果确实不同。

## 16.3　从项代数得到拟簇呈示

**命题 16.6（相对自由与呈示）。** 取生成元集 $X$，假设项代数 $\mathbf T_\Sigma(X)$ 非空（例如 $X\ne\varnothing$）。给定一组指定相等的项对 $S$，置
$$
\mathbf F_{\mathscr Q}(X\mid S)
  =\mathbf T_\Sigma(X)/\operatorname{Cg}^{\mathbf T_\Sigma(X)}_{\mathscr Q}(S).
\tag{16.3}
$$
对任意 $\mathbf B\in\mathscr Q$，将 $X$ 赋值到 $B$，而且使 $S$ 中每对项同值，恰当该赋值能唯一延拓为 $\mathbf F_{\mathscr Q}(X\mid S)\to\mathbf B$ 的同态。$S=\varnothing$ 时得到拟簇中的自由代数。

**证明。** 由[第四章](04_free_term_algebras.md)的项代数自由性，赋值唯一延拓为 $h:\mathbf T_\Sigma(X)\to\mathbf B$。$h$ 的像在 $\mathscr Q$，所以其核为相对同余。若赋值使 $S$ 成立，$\ker h$ 包含 $S$，因而包含 (16.3) 分母中的最小相对同余。于是 $h$ 经自然商唯一下降。反过来，任何从此商出发的同态复合商映射都会识别 $S$ 中的项对。商仍由变量像所生成，故下降后的同态也由赋值唯一决定。注意指定关系 $S$ 是在这些生成元上要求成立，不等于把每对项都当成对所有赋值有效的恒等式。

例如在无挠交换群的拟簇中，以 $x,y$ 生成并规定 $2x=2y$，则 $x-y$ 必须为零。赋值进入任何该拟簇成员，都只能给 $x,y$ 同一值；反过来同一赋值任意，所以呈示代数是由一个共同生成元自由生成的 $\mathbb Z$。不设无挠要求时，同一呈示商仍有一个非零的二挠元 $[x-y]$。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 在无挠交换群的拟簇中，求 $\mathbf A=\mathbb Z$ 的全部相对同余（用子群描述）。若要求 $0$ 与 $4$ 识别，普通同余和相对同余各生成哪个子群？

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 设 $A=\mathbb Z^2$、$N=\mathbb Z(4,2)$。分别求 $A/N$ 的通常群同构型与 $A/\operatorname{sat}(N)$ 的群同构型。给出后一商到 $\mathbb Z$ 的一个明确同构。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 在 $\mathbb Z^2$ 中令 $N_1=\mathbb Z(1,0)$、$N_2=\mathbb Z(1,2)$。证明它们分别对应无挠交换群拟簇中的相对同余，计算普通同余格中的并，以及相对同余格中的并。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 给 $(\mathbb N_0,+,0)$ 添一个吸收元 $\infty$，即 $\infty+n=n+\infty=\infty$ 对一切 $n$（包括 $\infty$）成立。以满足左消去律的带单位元半群为 $\mathscr Q$，求从空关系生成的最小相对同余，说明在哪一轮首次达到它。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 在无挠交换群的拟簇里，以 $x,y,z$ 为生成元，给定关系 $2x=2y$ 与 $x+z=0$。求相对呈示代数及每个生成元的像，并直接用任意目标无挠交换群的赋值核对其普适性。

</div>
