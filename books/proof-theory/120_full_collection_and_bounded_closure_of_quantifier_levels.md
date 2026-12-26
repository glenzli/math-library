# 第一百二十章　全汇集与任意有限量词交替层的有界闭包

第一百一十七章证明了在适当的汇集原则下，一块无界存在或全称的公式类能够容纳有界量词。对于含多个交替量词块的公式，同样的问题会反复出现：如果有界范围内每个输入都有一个使某个高复杂度条件成立的见证，是否能给出共同的上界而不增加无界量词交替次数？本章由全归纳取得全汇集模式，再用它逐层建立任意固定有限层级的闭包性质。

## 120.1 全归纳可以对任意公式汇集

仍在第一百一十二章的离散序底条件及算术语言下，写 $I$ 表示带任意参数的全部一阶普通归纳模式，不限制归纳公式的量词复杂度。

**定理 120.1（全见证汇集）。** 在满足 $I$ 的模型中，对于任意一阶公式 $\theta(x,\bar y,\bar p)$（不要求有界）和外部固定长度的见证元组 $\bar y=(y_1,\ldots,y_r)$，成立
$$
\begin{aligned}
&\forall x<a\,\exists\bar y\,\theta(x,\bar y,\bar p)\\
&\qquad\Longrightarrow \exists b\,\forall x<a\,
     \exists y_1<b\cdots\exists y_r<b\,\theta(x,\bar y,\bar p).
\end{aligned}
$$

**证明。** 沿用定理 116.2 的归纳公式
$$
P(k)=\exists b\,\left(k\le a\to
  \forall x<k\,\exists y_1<b\cdots\exists y_r<b\,\theta(x,\bar y,\bar p)\right).
$$
现在内部矩阵不一定有界，所以不能未经证明就把这式当作 $\Sigma^{\mathrm{p}}_1$ 公式；但全归纳 $I$ 允许任意一阶公式，因此这个实例合法。

在 $k=0$ 时可取 $b=0$，输入范围为空。若 $P(k)$ 成立且 $Sk>a$，同样取零即可满足 $P(Sk)$ 中的蕴涵。若 $Sk\le a$，则 $k<a$，从 $P(k)$ 取得前 $k$ 个输入的公共界 $b$，从假设取得新增输入 $k$ 的见证元组 $\bar v$。取 $c=S\max(b,v_1,\ldots,v_r)$，使旧见证及新增见证每个坐标都小于 $c$。$x<Sk$ 的任意输入由离散序分成 $x<k$ 与 $x=k$，故 $c$ 见证 $P(Sk)$。这样完成普遍步进。使用 $I$ 得 $\forall k\,P(k)$，在 $k=a$ 取值即得结论。过程中没有改变 $\theta$ 的真值条件，只扩张了见证界。若元组为空，可直接取 $b=0$ 而不需归纳。

称满足上述每个公式的每份汇集实例的模型满足**全汇集**，记为 $B_{\mathrm{all}}$。这里的记号是对一整套公式实例的简称，并非在模型内部量化所有公式的一条算术句子。定理 120.1 证明 $I$ 蕴涵 $B_{\mathrm{all}}$，不主张反向必然成立。

## 120.2 前束量词层级的明确约定

固定底理论 $\mathcal T$，包含离散序底条件、常量零以及全汇集模式 $B_{\mathrm{all}}$，讨论在其所有模型中对每个参数赋值一致的公式等价。令 $\Sigma^{\mathrm{p}}_0=\Pi^{\mathrm{p}}_0=\Delta_0$。递归约定：
$$
\Sigma^{\mathrm{p}}_{n+1}
=\{\exists\bar u\,\psi:\psi\in\Pi^{\mathrm{p}}_n\},\qquad
\Pi^{\mathrm{p}}_{n+1}
=\{\forall\bar u\,\psi:\psi\in\Sigma^{\mathrm{p}}_n\},
$$
并包含所有在 $\mathcal T$ 模型中与这些形式等价的公式。各个量词块的元组长度固定有限，允许空元组。因此如果某个公式用更少的块即可表达，它也可以通过空块或加入不出现在矩阵中的新鲜变量表示到更高层。因模型有零常量、论域非空，加入这样的空闲存在或全称量词不会改变公式真值。

**引理 120.2（否定对偶）。** 对任意 $n$，若 $\varphi\in\Sigma^{\mathrm{p}}_n$，则 $\neg\varphi\in\Pi^{\mathrm{p}}_n$，反向也成立。

**证明。** 在 $n=0$ 时有界公式对否定封闭。若 $\varphi$ 等价于 $\exists\bar u\,\psi$，其中 $\psi\in\Pi^{\mathrm{p}}_n$，则经典逻辑给 $\neg\varphi\equiv\forall\bar u\,\neg\psi$；归纳假设使 $\neg\psi\in\Sigma^{\mathrm{p}}_n$，故否定属于 $\Pi^{\mathrm{p}}_{n+1}$。全称方向同样将其否定写成存在并用归纳假设。外部自然数 $n$ 的归纳完成。这里「在 $\mathcal T$ 中等价」的代表替换可在否定中进行，因为对每个模型每个赋值真值一致。

## 120.3 每层对有界量词和布尔操作封闭

**定理 120.3（同层闭包）。** 在 $\mathcal T$ 中，任意 $\Sigma^{\mathrm{p}}_n$ 或 $\Pi^{\mathrm{p}}_n$ 公式类分别对有限合取、析取、有界存在和有界全称操作封闭；在同层闭包操作后可以构造同层前束代表。

**证明。** 在 $n=0$ 时，这是有界公式的定义。假设两类在第 $n$ 层具有这些闭包性质。先证 $\Sigma^{\mathrm{p}}_{n+1}$ 类。取两式的代表 $\exists\bar u\,\alpha$、$\exists\bar v\,\beta$，其中 $\alpha,\beta\in\Pi^{\mathrm{p}}_n$，并将绑定变量全部改名为新鲜互异变量，彼此不在对方矩阵自由出现。两式的合取等价于 $\exists\bar u\exists\bar v\,(\alpha\land\beta)$；析取也等价于 $\exists\bar u\exists\bar v\,(\alpha\lor\beta)$，因为若一支成立，可以给另一支无关的变量赋零。由归纳假设，合并矩阵属于 $\Pi^{\mathrm{p}}_n$，所以两种结果都仍在 $\Sigma^{\mathrm{p}}_{n+1}$。

对于有界存在，取代表 $\psi(x,\bar p)\equiv\exists\bar u\,\alpha(x,\bar u,\bar p)$，其中 $\alpha\in\Pi^{\mathrm{p}}_n$。将互不捕获的存在变量交换：
$$
\exists x<a\,\psi(x,\bar p)
\equiv\exists\bar u\,\exists x<a\,\alpha(x,\bar u,\bar p).
$$
其中界 $a$ 可为含参数的项，但不含 $x$ 及新见证变量 $\bar u$。根据归纳假设，有界存在后的矩阵仍在 $\Pi^{\mathrm{p}}_n$，所以没有增加层数。

对于有界全称，直接用全汇集取得
$$
\begin{aligned}
\forall x<a\,\psi(x,\bar p)
&\equiv\forall x<a\,\exists\bar u\,\alpha(x,\bar u,\bar p)\\
&\equiv\exists b\,\forall x<a\,
       \exists u_1<b\cdots\exists u_r<b\,
             \alpha(x,\bar u,\bar p).
\end{aligned}
$$
左至右使用全汇集（这里矩阵 $\alpha$ 可能有无界量词，因此不能仅凭有界矩阵汇集）；逆向舍去共同界即可。右端最外只有存在 $b$，其后归入矩阵的是有界全称和有界存在。反复应用第 $n$ 层的闭包假设，把这个矩阵规范为 $\Pi^{\mathrm{p}}_n$ 代表。因此该式仍属 $\Sigma^{\mathrm{p}}_{n+1}$。空见证元组直接使用闭包假设也可处理。含端点的有界量词采用 $x\le a\Leftrightarrow x<Sa$，所以无需另外论证。

最后证 $\Pi^{\mathrm{p}}_{n+1}$。对其中任意公式，取经典否定后由引理 120.2 得 $\Sigma^{\mathrm{p}}_{n+1}$ 代表。对两个负类公式的合取或析取，先用 De Morgan 律将其否定写成对应两个正类公式的析取或合取，按已经证明的正类闭包得到同层正类代表，再取否定得到目标负类代表。对有界存在、全称也一样，使用经典有界量词对偶后化为正类对应操作，取否定回到负类。此法覆盖全部操作，并未求助于新的层级。由外部 $n$ 的归纳得到每层闭包性质。

这种证明只在外部公式的有限交替层数上归纳。它没有在被研究的模型内部量化所有公式，也没有对一个任意非标准的「公式长度」执行无法说明的语法过程。

## 120.4 闭包性质与量词级数的实际辨别

例如给有界矩阵 $\theta(x,u,v,\bar p)$，公式
$$
\forall x<a\,\exists u\,\forall v\,\theta(x,u,v,\bar p)
$$
在全汇集下属于 $\Sigma^{\mathrm{p}}_2$。具体地，先对 $\forall v\,\theta$ 使用全汇集，将外层改成
$$
\exists b\,\forall x<a\,\exists u<b\,\forall v\,\theta(x,u,v,\bar p).
$$
为了保留两块结构，对于矩阵内的有界存在，有命题 119.3 的变换
$$
\exists u<b\,\forall v\,\theta
\equiv \forall d\,\exists u<b\,\forall v<d\,\theta.
$$
对 $x$ 的有界全称与 $d$ 的无界全称交换（界 $a$ 不含 $d$），得到
$$
\exists b\,\forall d\,\forall x<a\,\exists u<b\,
                      \forall v<d\,\theta(x,u,v,\bar p),
$$
其中最外只有 $\exists b\,\forall d$ 两个无界量词块，矩阵内部全有界。初次汇集的矩阵为无界全称，而后一次反例汇集的矩阵为有界公式；这两次汇集在逻辑强度上并不相同。一般闭包定理的价值在于把此过程扩展到任意有限交替层，而不须逐个重新发明类似推导。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十章)

<div data-mb-exercise="ch120-ex01">

**练习 120.1。** 若 $\theta(x,y,p)$ 已含无界全称量词，写出用于证明全汇集的归纳对象，说明为什么全归纳允许它、而一块存在归纳不再直接保证允许它。

</div>

<div data-mb-exercise="ch120-ex02">

**练习 120.2。** 对有界 $\alpha(u,v,p),\beta(r,s,p)$，将
$(\exists u\,\forall v\,\alpha)\land(\exists r\,\forall s\,\beta)$
写成同层两块存在—全称形式。给出两个方向的真值推导。

</div>

<div data-mb-exercise="ch120-ex03">

**练习 120.3。** 对有界 $\theta(x,u,v,p)$，将 $\exists x<a\,\forall u\,\exists v\,\theta(x,u,v,p)$ 规范为同层两块全称—存在公式。可先对它取否定，再利用全汇集及命题 119.3。

</div>

<div data-mb-exercise="ch120-ex04">

**练习 120.4。** 假设两个公式已在 $\Pi^{\mathrm{p}}_n$，用证明中对偶的方式说明其析取仍在这一层，并说明有界全称也能保持这一层。

</div>

<div data-mb-exercise="ch120-ex05">

**练习 120.5。** 在标准自然数里取 $\theta(x,u,v)=(u=x+1)\lor(v=0\land u=0)$，$a=3$。求 $\forall x<a\,\exists u\,\forall v\,\theta$ 的真值，并给出变换到正文最后两块规范式时可用的共同界 $b$；证明该 $b$ 为最小严格公共界。

</div>
