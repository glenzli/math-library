# 第五章　等式类与 Birkhoff 的 HSP 定理

两个运算表差异很大，也可能满足完全相同的恒等式。反过来，一条只在某个赋值下看见的规律，并不能用来限制整个代数类。上一章从给定的等式出发，用项代数的商构造自由对象；这一章反过来从一批代数出发，收集它们共有的全部等式，问还会有怎样的代数满足这些等式。要回答这个问题，关键是看什么构造不会丢失一条已经处处成立的等式。

## 5.1 三种保持等式的构造

固定集合大小的有限元签名 $\Sigma$，所有代数的底集非空。本章采用通常集合论的选择公理；积只取集合指标，不取真类指标。给定恒等式集合 $E$，记 $\operatorname{Mod}(E)$ 为满足它们的所有 $\Sigma$-代数，称这种类为**等式类**，也称为代数**簇**。给定一个代数类 $\mathcal K$，记 $\operatorname{Id}(\mathcal K)$ 为在 $\mathcal K$ 每个成员上成立的恒等式的集合。收集等式时，可固定一个可数无限的变量集 $Y$：每对项只含有限多个变量，换到 $Y$ 中不同的名字即可。重命名不改变是否处处成立，因为赋值可按名字一一转移，没用到的变量用一个固定元素补齐。

**定义 5.1（H、S、P）。** 对代数类 $\mathcal K$，用 $H(\mathcal K)$ 表示其成员的满同态像所成的类；用 $S(\mathcal K)$ 表示其成员的子代数（及其同构复制）所成的类；用 $P(\mathcal K)$ 表示集合指标的积（及其同构复制）所成的类。每种构造都允许不改变对象的特殊情形。空积按第三章约定为单元素代数。

这里的积把第三章的有限积公式原样用于任意集合指标：每种基本运算逐坐标算。某个符号的元数可能是 $3$，积却可以有无穷多个坐标；在每个坐标处仍只做一次三元运算。常元也逐坐标取各自的值。若积非空地取了许多因子，选择公理保证能逐坐标选出一个元组；空积有唯一的空元组。

**命题 5.2（恒等式沿 H、S、P 保持）。** 若 $\mathcal K$ 的每个成员都满足 $s\approx t$，则 $H(\mathcal K),S(\mathcal K),P(\mathcal K)$ 的每个成员都满足 $s\approx t$。因此 $\operatorname{Mod}(E)$ 对三种构造封闭。

**证明。** 先看非空子代数 $\mathbf B\subseteq\mathbf A$。任何在 $B$ 中的赋值也是在 $A$ 中的赋值。由于每个基本运算在 $\mathbf B$ 上用的是限制运算，按项的高度归纳，项在两者中的值相同，且都落在 $B$ 内。因此在 $\mathbf A$ 中的等式也在 $\mathbf B$ 中成立。

再看满同态 $h:\mathbf A\to\mathbf B$。给定在 $B$ 上的赋值，对 $s,t$ 中用到的每个变量选一个 $A$ 中的原像。只需选有限次；如需给其他变量赋值，可统一取 $A$ 中任一个元素。按第一章的项求值引理，先在 $\mathbf A$ 中求值再用 $h$，等于先对变量取 $h$ 再在 $\mathbf B$ 中求值。因此 $\mathbf A$ 的两个相同值，在 $\mathbf B$ 中也给出同一个值。特别地，满性用来提升任意赋值；只知道存在从 $\mathbf A$ 到 $\mathbf B$ 的同态是不够的。

最后，在积中给变量赋元组值。沿每个坐标投影，把原赋值变成在该因子中的赋值；项的求值逐坐标计算，这也可对项的高度归纳。两项在各因子中相等，所得元组便相同。若没有坐标，两边均为唯一元组。整个论证对 $\mathcal K$ 成立的每条等式可分别应用。

**例题 5.3（一个自然的类未必是等式类）。** 在带常元 $1$ 的乘法签名下，令 $\mathcal K$ 为所有非空群，但只保留乘法和单位，不保留求逆符号。这个类是否仍可仅由此签名的恒等式刻画？

**解。** 取整数加法群的这一代数，签名中的二元乘法解释为加法、常元 $1$ 解释为整数 $0$。在相同签名下，非负整数构成它的子代数：包含单位，且对加法封闭。但在这个子代数里，数值 $1$ 没有加法逆元，故不是群的乘法与单位结构。由命题 5.2，任何等式类都对子代数封闭，因此 $\mathcal K$ 不是这个签名下的等式类。若把逆元运算也放进签名，非负整数就不再是子代数，而且逆元公理确实能写成恒等式。这说明等式类始终相对于指定签名而言。

## 5.2 同一批代数怎样区分两个项

给定非空变量集 $X$，令 $T=T_\Sigma(X)$。对 $\mathbf B\in\mathcal K$ 及任意赋值 $v:X\to B$，记求值同态为 $\widehat v:T\to\mathbf B$，由第四章命题 4.3 给出。要把在这些赋值下永远等值的项合并起来，取关系
$$
(s,t)\in\theta_{\mathcal K,X}
\quad\Longleftrightarrow\quad
\widehat v(s)=\widehat v(t)\quad
\text{对每个 }\mathbf B\in\mathcal K\text{ 及每个 }v:X\to B .
$$
这是上述求值同态之核的交，故是同余。即使 $\mathcal K$ 是真类，实际出现的核也都属于集合 $\mathcal P(|T|\times|T|)$；这里形成的是一些关系的集合，再取交。若 $\mathcal K$ 为空，空交约定为全关系。

**命题 5.4（语义自由商可以逐坐标实现）。** 设 $F=T/\theta_{\mathcal K,X}$。则 $F$ 可嵌入一族代数的积，每个因子同构于某个 $\mathcal K$ 成员的子代数。特别地，$F$ 满足 $\operatorname{Id}(\mathcal K)$。若 $\mathbf A$ 也满足 $\operatorname{Id}(\mathcal K)$，则任意 $X\to A$ 唯一地延拓为同态 $F\to\mathbf A$。

**证明。** 令 $J$ 为那些实际出现的求值核 $\kappa$ 的集合。对每个 $\kappa\in J$，由第一同构定理，$T/\kappa$ 同构于任一实现该核的求值同态的像，后者是 $\mathcal K$ 某个成员的子代数。确立这一结论只需分别知道每个核的一个实现存在，不必将所有 $\mathcal K$ 成员做成一个大积。考虑集合指标的映射
$$
F\longrightarrow\prod_{\kappa\in J}T/\kappa,\qquad
[t]_{\theta_{\mathcal K,X}}\longmapsto([t]_\kappa)_{\kappa\in J}.
$$
由于 $\theta_{\mathcal K,X}\subseteq\kappa$，公式不依赖代表；各坐标都是商同态，故是同态。若两个元组相等，则两个代表属于每个 $\kappa$ 的同一类，因而在 $\theta_{\mathcal K,X}$ 下同余，所以映射单射。空的 $J$ 对应全关系的商和空积，这时同样单射。命题 5.2 现保证 $F$ 满足所有共同恒等式。

若 $\mathbf A$ 满足 $\operatorname{Id}(\mathcal K)$，给定 $v:X\to A$。对任一 $(s,t)\in\theta_{\mathcal K,X}$，将两项出现的有限多个变量换成 $Y$ 中不同的名字，便得到 $\operatorname{Id}(\mathcal K)$ 的一条等式。因此 $s,t$ 在 $\mathbf A$ 上的这个赋值相等，$\theta_{\mathcal K,X}\subseteq\ker\widehat v$。所以 $[t]\mapsto\widehat v(t)$ 在商上给出同态。它的唯一性源于第四章的自由性质及商投影的满性。

这个构造有两个作用：它不假定先找好一组公理，而且它让每个不同类都有至少一个能区分它们的坐标。下一步只要让变量集合足够大，就能从 $F$ 满射到指定的代数。

## 5.3 等式类恰好是哪一些封闭类

**定理 5.5（Birkhoff 的 HSP 定理）。** 对任意一类非空的 $\Sigma$-代数 $\mathcal K$，满足 $\operatorname{Id}(\mathcal K)$ 的全部代数，恰好是包含 $\mathcal K$ 且对 $H,S,P$ 封闭的最小类。因而，一个类是等式类，当且仅当它对满同态像、子代数与集合指标的积封闭（包括空积）。

**证明。** 记 $\mathcal V=\operatorname{Mod}(\operatorname{Id}(\mathcal K))$。它包含 $\mathcal K$，且由命题 5.2 对三种操作封闭。反过来，设 $\mathcal W$ 是任意这样的封闭类，并取 $\mathbf A\in\mathcal V$。令 $X=\{x_a:a\in A\}$，赋值 $x_a\mapsto a$。用命题 5.4 构造 $F$，其各坐标因子是来自 $\mathcal K$ 的子代数的同构复制，所以在 $\mathcal W$ 中。积在 $\mathcal W$ 中，$F$ 同构于积的一个子代数，故 $F\in\mathcal W$。同一命题给出 $F\to\mathbf A$ 的同态，$[x_a]$ 映到 $a$，因此满射。由 $H$ 封闭，$\mathbf A\in\mathcal W$。故 $\mathcal V$ 包含在每个这样的 $\mathcal W$ 内，就是最小封闭类。

若一个类由等式定义，保持性已经证明它封闭；反过来取 $\mathcal K$ 为一个已封闭的类自身，则最小封闭类就是 $\mathcal K$，所以它由自己的全部共同等式定义。空的 $\mathcal K$ 也不例外：它的共同等式包含两个不同变量相等，只能得到单元素代数，而它正是空积。

**推论 5.6（集合生成时，只需按 P、S、H 各做一次）。** 若 $\mathcal K$ 是一组代数的集合，则 $\operatorname{Mod}(\operatorname{Id}(\mathcal K))=H(S(P(\mathcal K)))$。换言之，每个满足共同等式的代数都是某个 $\mathcal K$ 成员之积的子代数的满同态像。

**证明。** 仍取定理 5.5 中的 $X,T,F$。每个求值核 $\kappa$ 的实现 $(\mathbf B,v)$ 可以在集合
$$
\{(\mathbf B,v):\mathbf B\in\mathcal K,\ v:X\to B\}
$$
中选择一个，记为 $(\mathbf B_\kappa,v_\kappa)$。对这些实现，$T/\kappa$ 嵌入 $\mathbf B_\kappa$。将命题 5.4 的嵌入逐坐标复合，就把 $F$ 嵌入 $\prod_{\kappa\in J}\mathbf B_\kappa$。再用 $F\to\mathbf A$ 的满同态得到所求表示；若指标为空则仍用空积。另一方向是命题 5.2。集合假设保证这一步能直接在一个集合中选取实现；定理 5.5 的闭包结论用核的集合，避免了对真类直接取积。

## 5.4 用一个很小的代数识别一条规律

**例题 5.7（两元素幺半群生成什么等式类）。** 令 $\mathbf B=(\{0,1\},\max,0)$，签名只有一个二元运算和一个单位常元。若 $s,t$ 是这个签名的项，证明 $s\approx t$ 在 $\mathbf B$ 中成立，当且仅当两项使用了相同的变量集合。由此描述 $\operatorname{Mod}(\operatorname{Id}(\{\mathbf B\}))$。

**解。** 在 $\mathbf B$ 中，$s$ 的值为 $1$ 当且仅当 $s$ 里至少有一个出现过的变量取值为 $1$。这个描述在叶子处直接成立；合并两个子项时取最大值，相当于把出现变量的集合取并。所以若两项使用相同的一组变量，任何赋值下都给出相同的值。若变量集合不同，取一个恰在一侧出现的变量赋值为 $1$，其余赋值为 $0$，便区分了它们，故该恒等式不成立。

$\mathbf B$ 的二元运算满足结合、交换、幂等，并以 $0$ 为单位。因此任何满足其共同等式的代数都是带单位的并半格（以二元并及其单位为签名）。反过来，在任何满足这四条规律的代数里，一个项可由结合律打平，由交换律任意重排，由幂等律删除重复变量，由单位律删除常元；当没有变量时就只剩单位。因此在相同变量集合上的一切项都等值，它们满足 $\mathbf B$ 的全部恒等式。故由 $\mathbf B$ 生成的簇正是这个等式类。

我们已经知道怎样由一个代数类分辨项。下一章则回到一个代数本身，考察同余之间怎样相交、相连，以及什么时候能够把两个商的相容信息拼回原代数。

对照资料：[Birkhoff，On the Structure of Abstract Algebras](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-structure-of-abstract-algebras/D142B3886A3B7A218D8DF8E6DDA2B5B1)、[Burris 与 Sankappanavar，A Course in Universal Algebra](https://math.uwaterloo.ca/~snburris/htdocs/ualg.html)。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　证明可左消去的幺半群（$ab=ac$ 蕴含 $b=c$）对子代数和任意集合指标的积封闭，但对满同态像不封闭。可考虑把 $(\mathbb N_0,+,0)$ 的所有正整数认成一类。由此说明带前提的等式断言与单条恒等式有何不同。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　在阿贝尔群的签名 $(+,-,0)$ 中，证明每个项都可在阿贝尔群里改写成有限个变量的整数线性组合。证明一个恒等式在 $\mathbb Z$ 上成立当且仅当它在所有阿贝尔群上成立。用自由阿贝尔群的有限支撑元组另给出任意阿贝尔群是某个 $\mathbb Z$ 的幂的子代数的满同态像的直接构造。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　对例题 5.7 的等式类，任给非空集合 $X$，证明由 $X$ 自由生成的代数可取为所有有限子集的集合 $\mathcal P_{\mathrm{fin}}(X)$。写出其到任意同类代数的赋值延拓，并区分“$X$ 有限”与“签名有限元”对自由代数大小的影响。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　在空签名下，取一个二元素代数 $D$。证明只用有限积、子代数和满同态像不能从 $D$ 得到任何无限代数。再证明 $\operatorname{Mod}(\operatorname{Id}(\{D\}))$ 包含所有非空集合，并给出把可数无限集嵌入 $D^{\mathbb N}$ 的映射。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设 $\mathbf B$ 是大小为 $m$ 的有限代数，且 $n\ge1$。证明由 $\mathbf B$ 的等式类的任意 $n$ 元生成代数都至多有 $m^{m^n}$ 个元素。再取 $\mathbf B=(\{0,1\},+,0)$，其中 $+$ 为模二加法，求它所生成的簇的 $n$ 元自由代数的精确大小。

</div>
