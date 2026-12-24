# 第四十七章　类型可以代入自身，为什么规约还是会停

上一章的多态恒等 $I$ 可以用它自己的类型 $P=\forall X.(X\to X)$ 实例化。于是不能靠“每次消去全称量词都会让实例化后的类型变短”来证明终止：量化体取得的类型实参可能比原来的类型还长。真正有用的归纳对象是原本的类型表达式。进入量化体前，不把选中的类型树复制进去，而把类型变量解释为一份可替换的规约证书。

## 47.1 候选集：变量进去，规约与中性展开留在里面

令 $\mathcal U$ 为无类型 λ 项（允许自由变量、按改名取商）的集合。规约是允许在任意项内位置发生的单步 $\beta$ 规约，记作 $\to$。记 $\mathsf{SN}$ 为没有无限规约链的项。每个项只有有限多个一步规约位置，因此对 $t\in\mathsf{SN}$，由有限分支树的 König 引理，所有规约长度有最大值，记为 $h(t)$；若 $t\to t'$ 则 $h(t')<h(t)$。

本章把不是 λ 抽象的项称为**中性项**。在此约定下，变量和一切应用都是中性的，包括本身是红式的应用。一个**候选集**是 $R\subseteq\mathcal U$，满足：
1. $R\subseteq\mathsf{SN}$；
2. 若 $t\in R$ 且 $t\to t'$，则 $t'\in R$；
3. 若中性项 $t$ 的每个一步后继都在 $R$，则 $t\in R$。

条件 3 特别使每个无后继的变量属于所有候选集。$\mathsf{SN}$ 自身也是候选集：无限链若存在，必先进入某一个不强正规的后继。任意非空族的候选集之交仍是候选集，三项逐一继承；这里非空是族的条件，若在全集 $\mathcal U$ 中取空交，就会把无限自循环项也包括进去。

**引理 47.1（箭头候选）。** 对候选集 $R,S$，令
$$
R\Rightarrow S=\{t\in\mathcal U:\ \forall u\in R,\ t\,u\in S\}.
$$
则 $R\Rightarrow S$ 仍是候选集。

**证明。** 任取变量 $z$，必有 $z\in R$。若 $t$ 在新集合里，$t\,z\in S\subseteq\mathsf{SN}$；如果 $t$ 有无限规约链，放在左槽也给出 $t\,z$ 的无限链，矛盾。这是条件 1。条件 2 来自对任意固定的 $u\in R$，每步 $t\to t'$ 也给 $t\,u\to t'\,u$，而 $S$ 对后继封闭。

验证条件 3 时，固定一个中性的 $t$ 并假定它每个一步后继都在 $R\Rightarrow S$。我们对每个 $u\in R$ 的高度 $h(u)$ 归纳。应用 $t\,u$ 没有根部红式，因为 $t$ 不是抽象。在 $t$ 内规约，一步后继属于 $S$，由对 $t$ 的假设；在 $u$ 内规约，则 $u'\in R$ 且高度下降，由对 $u$ 的归纳。两类覆盖所有一步后继，所以对中性应用 $t\,u$ 使用 $S$ 的条件 3，得到 $t\,u\in S$。因 $u$ 任意，结束。$\square$

**引理 47.2（单个红式的受控展开）。** 若 $s,u\in\mathsf{SN}$，且 $s[u/x]\in R$，则 $(\lambda x.s)u\in R$。

**证明。** 在满足假设的二元组上按 $h(s)+h(u)$ 归纳。根部规约产物已经在 $R$。若 $s\to s'$，避捕获代入把这条指定规约搬到 $s[u/x]$ 中，因此 $s'[u/x]\in R$，由归纳可把该后继展开。若 $u\to u'$，逐一规约代入所得的每份 $u$，得到 $s[u/x]\to^{*}s[u'/x]$；自由的 $x$ 有几份就作几步，没有出现时一步也不用。由条件 2 得新收缩结果属于 $R$，再用归纳。于是红式的每一步后继都在 $R$；它本身是应用，故用条件 3。只检查根部收缩不够：如果它丢弃了一个不终止的实参，原红式仍可先在实参中无限规约。$\square$

## 47.2 量化遍历的是候选集，不是更大的语法树

令 $\mathfrak C$ 为所有候选集组成的集合；它是 $\mathcal P(\mathcal U)$ 的子集，且 $\mathsf{SN}\in\mathfrak C$。给每个所需的自由类型变量分配一个候选集，记作赋值 $\rho$。递归解释类型：
$$
\begin{aligned}
\llbracket X\rrbracket_\rho &=\rho(X),\\
\llbracket A\to B\rrbracket_\rho
 &=\llbracket A\rrbracket_\rho\Rightarrow\llbracket B\rrbracket_\rho,\\
\llbracket\forall X.A\rrbracket_\rho
 &=\bigcap_{R\in\mathfrak C}\llbracket A\rrbracket_{\rho[X\mapsto R]}.
\end{aligned}
$$
最后一行固定 $\rho$ 在其他变量上的值，只沿 $X$ 这一槽变化。每次递归进入的是表达式 $A$，不是另一个任取的更长类型；箭头和非空交封闭保证解释总是候选集。再对类型作归纳可知解释只依赖其自由变量上的赋值。

**命题 47.1（类型代入解释式）。** 对避捕获代入，
$$
\llbracket A[B/X]\rrbracket_\rho
 =\llbracket A\rrbracket_{\rho[X\mapsto\llbracket B\rrbracket_\rho]} .
$$

**证明。** 变量分是否等于 $X$；箭头用两支的归纳结果。全称型先将束缚名字改为 $Y$，异于 $X$ 且不自由出现于 $B$。在交集的某一项，固定 $R\in\mathfrak C$，用赋值 $\rho[Y\mapsto R]$ 应用归纳假设。此时 $B$ 的解释不因 $Y$ 槽改变，且两个不同槽的更新可交换。因此该项正等于右边全称解释交集里的同一 $R$ 项。沿全部 $R$ 取交就完成。$\square$

## 47.3 由定型树把实际运行交给一个候选集

**定理 47.1（基本引理，擦除版本）。** 若 $\Delta;\Gamma\vdash t:A$，固定 $\Delta$ 上的候选赋值 $\rho$。对 $\Gamma$ 中每个声明 $x:B$，任选 $\sigma(x)\in\llbracket B\rrbracket_\rho$，令 $\sigma$ 为这组项的避捕获同时代入。则
$$
|t|\sigma\in\llbracket A\rrbracket_\rho .
$$

**证明。** 按定型树归纳。变量是 $\sigma$ 的假设；应用是箭头的定义。对项抽象，先使束缚变量 $x$ 对 $\sigma$ 的所有代入项新鲜。记已代换的体为 $s$，参数候选为 $R$、结果候选为 $S$。对任意 $u\in R$，扩展 $\sigma$ 把 $x$ 指到 $u$，由归纳得到 $s[u/x]\in S$。取一个对 $s$ 新鲜的变量 $z\in R$，得 $s[z/x]\in\mathsf{SN}$；这个代替只是自由变量改名，因此 $s\in\mathsf{SN}$。对每个 $u\in R$ 现在可以用引理 47.2，推出 $(\lambda x.s)u\in S$，即所需的箭头归属。

对类型抽象 $\Lambda X.t_0$，固定任一 $R\in\mathfrak C$，将 $\rho$ 扩展为 $\rho[X\mapsto R]$。因 $\Gamma$ 不含自由的 $X$，原来的 $\sigma$ 在扩展赋值下仍满足全部前提；归纳使擦除后的体属于相应候选。擦除不保留这个类型抽象，而见证对任意 $R$ 都有效，正好得交集归属。对类型应用 $t_0[B]$，归纳给出擦除的 $t_0$ 属于那个交集。取其中 $R=\llbracket B\rrbracket_\rho$ 的一项，再用命题 47.1，把该项识别为结果类型的解释。擦除不保留类型应用，故这个归属就是结论。$\square$

**定理 47.2（System F 强正规化）。** 每个在上一章所定义系统中定型的项，对两种红式的任意位置规约都强正规。

**证明。** 在定理 47.1 取所有自由项变量的恒等代入；变量确实在每个候选中。赋值可任取，例如所有自由类型变量都解释为 $\mathsf{SN}$。故 $|t|\in\mathsf{SN}$。若有无限带标注规约链，其中若含无穷多项规约，擦除后略去不变的类型步，即得到无限无类型 $\beta$ 链，矛盾。否则自某处起只剩类型规约。数原项中的类型抽象与类型应用节点，一步类型规约恰删去一个抽象和一个应用；类型代入不复制任何项构造。这个非负整数不能一直减二，仍矛盾。$\square$

所以在有限带标注项上，任意选红式的策略都必停。这不提供仅依赖类型长度的时间界，也不声称加入递归、额外规约规则后同一证明仍有效。候选法的经典来源可参见 [Girard、Lafont 与 Taylor，《Proofs and Types》第十四章](https://paultaylor.eu/stable/Proofs%2BTypes)；这里使用的是无类型擦除候选，并在最后单独控制被擦除的步。

## 47.4 练习

<div data-mb-exercise="ch47-ex01">

**47.1** 用 $\Omega=(\lambda x.x\,x)(\lambda x.x\,x)$ 说明空族交集的例外。另给一个强正规项，使只检查这个项本身、完全不测试它可接受的输入，会漏掉一次可能的发散应用。

</div>

<div data-mb-exercise="ch47-ex02">

**47.2** 取任意候选集 $R$。证明 $\lambda x.x$ 属于 $R\Rightarrow R$。指出证明的哪一步真的用到了实参属于候选而不只是知道根红式会收缩。

</div>

<div data-mb-exercise="ch47-ex03">

**47.3** 说明当 $x$ 在 $s$ 中零次、两次自由出现时，引理 47.2 的实参规约分支分别怎样处理。给一个不满足 $u\in\mathsf{SN}$ 而根收缩结果为变量的反例。

</div>

<div data-mb-exercise="ch47-ex04">

**47.4** 设 $X\ne Y$，且 $Q$ 是没有自由的 $Y$ 的类型。展开 $\llbracket\forall Y.(X\to Y)\rrbracket_{\rho[X\mapsto\llbracket Q\rrbracket_\rho]}$，逐项核对它等于将自由的 $X$ 先代成 $Q$ 后的解释。说清量化的是哪个槽。

</div>

<div data-mb-exercise="ch47-ex05">

**47.5** 对第 46 章的 $I=\Lambda X.\lambda x:X.x$ 和 $P=\forall X.(X\to X)$，计算 $I[P]\,I$ 的两种规约及对应的擦除。再说明若从一个有 $2m+1$ 个类型抽象与类型应用节点的项开始，此后只许作类型规约，则最多能作几步。

</div>
