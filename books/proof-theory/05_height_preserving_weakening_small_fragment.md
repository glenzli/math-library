# 第五章　合取片段的保高度弱化

黑板上已有一棵很短的证明：从 $p\land q$ 得到 $q\land p$。把左边的合取拆开，右边就有两个小任务：在前提 $p,q$ 下分别证明 $q$ 和 $p$。现在题目多给了一个前提 $r$。我们没打算用它，可是只在证明的最后一行添上 $r$，那一行就和上一行对不上了：拆开 $p\land q$ 并不会使 $r$ 消失。再想一步，如果多给的不是原子 $r$，而是一个很长的合取式，是否要花几层推理把它拆开，才能让证明接纳它？这里有两件容易混在一起的事：一件是每行可以列出多少前提，另一件是从结论走到树叶要经过多少步。我们要做的是改好每一行，同时不多走一步。

## 5.1 把上下文写在纸上

第三章关心的是拆开一个已有的合取前提会不会丢失可证性。现在的问题不同：原先那棵树已经给定，我们想知道添入前提之后，还能否保持它的高度。要回答这个问题，得先看清每一步规则如何处理没有被拆开的前提。

**定义 5.1（公式、上下文与无切推导）。** 固定一个可数无限的原子集合。公式由原子和二元联结词 $\land$ 有限次生成，没有其他联结词或常元。公式按写法区分，例如 $p\land q$ 与 $q\land p$ 在 $p\ne q$ 时是不同的公式。

上下文是公式的有限多重集，允许为空。逗号表示多重集相加：$\Gamma,A$ 向 $\Gamma$ 添入一份 $A$，$\Gamma,\Delta$ 把两个上下文的重数逐项相加。因此书写次序不重要，但 $A,A$ 与 $A$ 是两个不同的上下文。序列写作 $\Gamma\Rightarrow C$，左端是上下文，右端恰有一个公式。

记本章的系统为 $\mathcal S$。它的规则表如下，其中 $p$ 是任意原子，$A,B,C$ 是任意公式，$\Gamma$ 是任意上下文：

$$
\overline{\Gamma,p\Rightarrow p}\;(\mathrm{Id})
\qquad
\frac{\Gamma,A,B\Rightarrow C}{\Gamma,A\land B\Rightarrow C}\;(\land L)
\qquad
\frac{\Gamma\Rightarrow A\qquad\Gamma\Rightarrow B}
     {\Gamma\Rightarrow A\land B}\;(\land R).
$$

推导是有限的树，叶子是初始式 $\mathrm{Id}$，其余节点须由表中的规则从直接前提得到。不另设弱化、收缩或切规则；也不另设交换规则，因为上下文本来就不记录次序。

从结论往上读，$\land L$ 选中左端的一份 $A\land B$，用一份 $A$ 和一份 $B$ 替换它。被选中的这份合取式叫作该步的主公式，其余前提照抄。$\land R$ 则把右端的合取分成两个任务，两边看到的是**同一个上下文**，不是把上下文分成两包。还有一点要留意：$\mathrm{Id}$ 的右端必须是原子 $p$，左端必须有一份 $p$，但其余前提可以是任意公式。允许这些旁项的是初始式本身，并不是在某个更短的初始式后接了一步弱化。

**定义 5.2（高度与保高度弱化）。** 初始式的高度为 $0$。一次 $\land L$ 所得推导的高度比其直接前提的推导高度大 $1$；一次 $\land R$ 所得推导的高度是两棵前提树高度的最大值加 $1$。换句话说，高度只数最长的一条分支，不把两条分支的长度相加。

若对任意 $\Gamma,\Delta,C$，给定一棵 $\Gamma\Rightarrow C$ 的高度为 $h$ 的推导，都能仅用原规则得到一棵 $\Gamma,\Delta\Rightarrow C$ 的高度不超过 $h$ 的推导，就称弱化是**保高度可容许的**。若只保证有推导而不控制高度，则只称它可容许。

**例题 5.3（为什么不能只改末行）。** 对互异的原子 $p,q,r$，写出导入中的推导，计算它的高度，并检查只在末行左端添入 $r$ 会在哪里出错。

**解。** 原树可以写成

$$
\frac{
  \dfrac{\overline{p,q\Rightarrow q}\;(\mathrm{Id})
     \qquad \overline{p,q\Rightarrow p}\;(\mathrm{Id})}
    {p,q\Rightarrow q\land p}\;(\land R)
}{p\land q\Rightarrow q\land p}\;(\land L).
$$

两个叶子的高度都是 $0$，中间一行的高度是 $1$，整棵树的高度是 $2$。如果只把末行改成 $r,p\land q\Rightarrow q\land p$，按定义 5.1，原来的 $\land L$ 就需要前提 $r,p,q\Rightarrow q\land p$。补上这一行还不够：它上面的 $\land R$ 又要求两个分支都带着 $r$。失败的不是添入 $r$ 的想法，而是只改动一行的做法。

## 5.2 给每个节点添入同一份上下文

例题 5.3 提示了一种做法：把新增前提一路带到树叶。但“每行都添”还不是证明。需要逐一核对的是：改过的叶子仍是初始式，改过的相邻几行仍构成原来那一步规则。

**命题 5.4（合取片段的保高度弱化）。** 在定义 5.1 的系统 $\mathcal S$ 中，设 $\Gamma,\Delta$ 为任意有限上下文，$C$ 为任意公式，$D$ 为一棵 $\Gamma\Rightarrow C$ 的推导。将 $D$ 的每个节点左端都加上同一个 $\Delta$，右端保持不变，所得的树是 $\Gamma,\Delta\Rightarrow C$ 的推导。它保留原树的分支结构和各节点的规则名，按定义 5.2 计算的高度与 $D$ 完全相同。

**证明。** 对 $D$ 的高度 $h$ 归纳。归纳断言包括该高度的所有推导以及所有有限的附加上下文 $\Delta$。

若 $h=0$，原树是一条初始式，形如 $\Gamma_0,p\Rightarrow p$。添入 $\Delta$ 后得到 $\Gamma_0,\Delta,p\Rightarrow p$，仍是定义 5.1 的初始式，因为 $\Gamma_0,\Delta$ 可以是任意上下文。高度仍是 $0$。

若 $h>0$，末步只能是 $\land L$ 或 $\land R$。

- 若末步是 $\land L$，原结论形如 $\Gamma_0,A\land B\Rightarrow C$，直接前提是 $\Gamma_0,A,B\Rightarrow C$。前提树的高度是 $h-1$。归纳假设给出逐节点添入 $\Delta$ 后的前提树，其高度仍是 $h-1$。现在接上原来的左规则：
  $$
  \frac{\Gamma_0,\Delta,A,B\Rightarrow C}
       {\Gamma_0,\Delta,A\land B\Rightarrow C}\;(\land L).
  $$
  即使 $\Delta$ 也含有 $A\land B$，这一步仍可选原结论中的那一份为主公式；新增的副本属于旁项。新树的高度为 $1+(h-1)=h$。

- 若末步是 $\land R$，原结论形如 $\Gamma\Rightarrow A\land B$，两棵前提树分别推出 $\Gamma\Rightarrow A$ 与 $\Gamma\Rightarrow B$。设它们的高度为 $h_1,h_2$，则两者都小于 $h$。分别应用归纳假设，得到高度仍为 $h_1,h_2$ 的两棵前提树。它们的左端现在仍完全相同，都是 $\Gamma,\Delta$，因此可以接上
  $$
  \frac{\Gamma,\Delta\Rightarrow A\qquad\Gamma,\Delta\Rightarrow B}
       {\Gamma,\Delta\Rightarrow A\land B}\;(\land R).
  $$
  整棵树的高度仍为 $1+\max(h_1,h_2)=h$。

两种末步都只重用原来的合取规则，没有另接一步弱化。归纳由此完成。

这里保住的不仅是某个高度上界，而是给定树的高度。若 $\Delta$ 为空，树不变；若一次添入许多公式，也不必逐份添入再累加代价。比如，若一个目标上下文 $\Sigma$ 对每种公式所保留的份数都不少于 $\Gamma$，直接取两者的重数之差作 $\Delta$ 即可。要比较的是份数，而不只是某个公式有没有出现过。

## 5.3 改造一棵树，不是求最短的一棵

**例题 5.5（新增的合取式可以原样留下）。** 取互异的原子 $p,q,r,s$，令 $F=p\land q$，$G=r\land s$。先写一棵末步为 $\land R$ 的 $F,r\Rightarrow q\land r$ 的推导，再向它添入一份 $F$ 和一份 $G$，保持原来的规则和高度。

**解。** 左分支要从 $F$ 中取出 $q$，右分支则可以直接用已有的 $r$：

$$
\frac{
  \dfrac{\overline{p,q,r\Rightarrow q}\;(\mathrm{Id})}
       {F,r\Rightarrow q}\;(\land L)
  \qquad
  \overline{F,r\Rightarrow r}\;(\mathrm{Id})
}{F,r\Rightarrow q\land r}\;(\land R).
$$

按命题 5.4 取附加上下文为 $F,G$，得到

$$
\frac{
  \dfrac{\overline{p,q,r,F,G\Rightarrow q}\;(\mathrm{Id})}
       {F,F,r,G\Rightarrow q}\;(\land L)
  \qquad
  \overline{F,F,r,G\Rightarrow r}\;(\mathrm{Id})
}{F,F,r,G\Rightarrow q\land r}\;(\land R).
$$

左分支仍只拆一份 $F$。另一份 $F$ 和整个 $G$ 都留在初始式里；右分支则没有拆开任何合取式。虽然两条分支使用前提的方式不同，末步所要求的却是上下文相同，所以两边都写入了同样的新增前提。两棵树的高度都是 $1+\max(1,0)=2$。

**例题 5.6（最小高度可以下降）。** 取互异的原子 $p,q$。在 $\mathcal S$ 中比较 $p\land q\Rightarrow p$ 与 $p,p\land q\Rightarrow p$ 的最小推导高度，并说明这与命题 5.4 是否矛盾。

**解。** 第一个序列可从初始式 $p,q\Rightarrow p$ 用一次 $\land L$ 得到，因此有高度为 $1$ 的推导。它不可能有高度为 $0$ 的推导：左端只有合取式，没有一份原子 $p$，不符合 $\mathrm{Id}$。第二个序列本身就是初始式，最小高度为 $0$。

命题 5.4 仍然可以把第一棵树变成高度为 $1$ 的树：在初始式和结论里各添一份 $p$，保留原来的 $\land L$。只不过现在已经有一条更短的路，根本不用拆合取式。“给定的树可以保高改造”和“改造前后的最小高度相等”，是两个不同的断言。

## 5.4 初始式划出的边界

归纳证明的第一步用到了初始式中的任意旁项。如果收紧这条许可，两条合取规则即使原封不动，弱化的结论也会改变。

**反例 5.7（不允许初始式带旁项）。** 保持定义 5.1 的公式、上下文和两条合取规则，只把初始式换成 $\overline{p\Rightarrow p}$，其中 $p$ 是任意原子。取互异的原子 $p,q$。在这个变式中，$p\Rightarrow p$ 可推导，但 $p,q\Rightarrow p$ 不可推导。

要看后一点，只需检查末步。左端有两份公式，不符合新的初始式；右端是原子，不能是 $\land R$ 的结论；左端全是原子，又没有可供 $\land L$ 选择的主公式。规则表已经查完，所以不是再多给几层高度就能补救。命题 5.4 依赖的是 $\mathcal S$ 的规则，不能移用于一般线性逻辑中的任意资源。

**例题 5.8（初始式只准旁置原子）。** 还有一种改法：保留 $\Gamma,p\Rightarrow p$ 的形式，但要求 $\Gamma$ 的每个成员都是原子。其余规则与定义 5.1 完全相同，所得系统记为 $\mathcal S_{\mathrm a}$。对互异的原子 $p,q,r$，从 $p\Rightarrow p$ 的左端添入 $q\land r$，求新序列的最小推导高度。

**解。** 原序列是高度为 $0$ 的初始式。添入合取式后，不能再直接用初始式，因为旁项 $q\land r$ 不是原子。不过可以先把它拆开：

$$
\frac{\overline{p,q,r\Rightarrow p}\;(\mathrm{Id})}
     {p,q\land r\Rightarrow p}\;(\land L).
$$

所以新序列的最小高度恰是 $1$。这和反例 5.7 的失败不同：初始式仍允许旁项，只是旁项必须先拆到原子为止。若添入的是好几个合取式，需要多付出多少高度？练习 5.5 把这个问题化成对合取号的计数。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 在 $\mathcal S$ 中，已有两棵推导，分别推出 $\Gamma_1\Rightarrow A$ 和 $\Gamma_2\Rightarrow B$，高度为 $h_1,h_2$。只许给每棵树统一添入一个上下文，再用一次 $\land R$ 拼合。按逐公式的重数比较，求拼合时最小的公共左端，并给出这样拼出的树的高度。

取互异的原子 $p,q,r$，令 $F=q\land r$。当 $\Gamma_1=p,p,F$、$\Gamma_2=p,F,F$、$A=p$、$B=q$ 时，画出一棵按此法拼出的树，两棵原推导分别取高度 $0$ 和 $1$。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 固定 $\mathcal S$ 中的一棵推导，给每个节点 $v$ 的左端分别添入一个有限上下文 $\Delta_v$，右端不变。要求每个节点仍用原规则，并且每一步 $\land L$ 仍选原来那份主公式。证明新树合法当且仅当所有 $\Delta_v$ 相同。若不再固定主公式，但仍要求保留各节点的规则名，给出一个高度为 $1$ 的反例，说明这个必要条件可以失效。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 固定一个原子 $p$。令 $d_p(F)$ 为从公式 $F$ 的树根走到某个 $p$ 叶子所需的最少边数；没有这种叶子时取 $\infty$。令 $d_p(\Gamma)$ 为上下文内这些值的最小值，空上下文取 $\infty$。证明在 $\mathcal S$ 中，$\Gamma\Rightarrow p$ 可推导恰当且仅当 $d_p(\Gamma)<\infty$，有限时该值就是最小推导高度。再对每个整数 $n\ge 1$，找一个上下文，使添入一个合取式后，到 $p$ 的最小推导高度恰好下降 $n$。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 在 $\mathcal S$ 的规则之外，暂准许在树中使用标记 $W$：

$$
\frac{\Gamma\Rightarrow C}{\Gamma,\Delta\Rightarrow C}\;(W),
$$

其中 $\Delta$ 为任意有限上下文。给这种树计高度时，初始式和两条合取规则照常计，$W$ 节点与其直接前提等高。证明任一这样的树都能换成 $\mathcal S$ 中末序列相同的推导，普通高度恰等于刚才所记的高度。为什么不能直接用所记高度作归纳参数？

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 在例题 5.8 的系统 $\mathcal S_{\mathrm a}$ 中，令 $c(\Delta)$ 为 $\Delta$ 中所有公式的合取号总数，同一公式的各份副本分别计数。证明：若 $\Gamma\Rightarrow C$ 有高度为 $h$ 的推导，则 $\Gamma,\Delta\Rightarrow C$ 有高度至多为 $h+c(\Delta)$ 的推导。再对每个整数 $m\ge 0$，构造 $h=0$、$c(\Delta)=m$ 且新序列的最小推导高度恰为 $m$ 的例子。

</div>
