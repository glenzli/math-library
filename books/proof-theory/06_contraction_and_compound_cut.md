# 第六章　保高度收缩与复合切的消去

想把两段证明接起来：第一段得到了 $p\land q$，第二段把 $p\land q$ 当作前提，拆开后再用。第四章处理过中间公式是原子时该怎样接。这里两棵树碰巧一边刚合出 $p\land q$，另一边就要拆开它，合成再拆开的两步理应不必保留。把这一刀分成“传入 $p$”和“传入 $q$”两刀后，第一段证明的上下文却会被带入两份。若不知道怎样安全地合并这两份上下文，就还不能声称切已经消掉。

## 6.1 同一个左位置怎样拆开

沿用第五章定义 5.1 的系统 $\mathcal S$：公式由原子与 $\land$ 生成，前件是有限多重集，后件有且只有一式。它只有
$$
\overline{\Gamma,p\Rightarrow p}\;(\mathrm{Id}),
\qquad
\frac{\Gamma,A,B\Rightarrow C}{\Gamma,A\land B\Rightarrow C}\;(\land L),
\qquad
\frac{\Gamma\Rightarrow A\qquad\Gamma\Rightarrow B}
     {\Gamma\Rightarrow A\land B}\;(\land R).
$$
这里 $p$ 是原子，$\Gamma$ 可以为空，旁项公式可以是任何合取式。高度按定义 5.2 计。保高度弱化已由命题 5.4 得到：可把任意有限上下文照搬到所有节点而不增加树高。下面说“指定一份公式”时，是指定多重集里的一次出现；有其他同式出现也不随它一起改。

**引理 6.1（两条合取规则都保高度可逆）。** 在 $\mathcal S$ 中，给定一棵高度为 $h$ 的 $\Gamma,A\land B\Rightarrow C$ 推导，可把指定的一份 $A\land B$ 拆成 $A,B$，得到 $\Gamma,A,B\Rightarrow C$ 的高度至多为 $h$ 的推导。给定一棵高度为 $h$ 的 $\Gamma\Rightarrow A\land B$ 推导，也可以分别得到 $\Gamma\Rightarrow A$ 和 $\Gamma\Rightarrow B$ 的高度至多为 $h$ 的推导。

**证明。** 先证明左拆分，按原树的高度归纳。如果最后一步是 $\mathrm{Id}$，证明所用的原子出现在 $\Gamma$ 中，不可能是那个待拆合取，所以拆完仍是初始式。如果是 $\land R$，所标的一份合取在两个前提中各有一份对应的旁项。分别在两棵更矮的树上用归纳假设，前件仍相同，可以重接 $\land R$。如果是 $\land L$，先辨认这步拆的是哪一次出现。若它正是指定的一份，直接取原前提树即可；若是另一次出现，指定份在原前提里仍是旁项。对原前提应用归纳假设，再合回末步实际处理的两项。每次重接都至多增加一步，正好用掉旧末步所占的那一步高度。

再证明右拆分，同样对高度归纳。末步不可能是 $\mathrm{Id}$，因为右端不为原子。若末步是 $\land R$，两棵前提树就是所求；若是 $\land L$，先把原前提树的后件拆出两支，再分别把原来那次 $\land L$ 接回。两支各自的高度仍不超过 $h$。

这不同于第三章的有序前提表演算。第三章的初始式不允许任意旁项且把结构步显式计入高度；在这里，初始式可原样保住，没有额外的结构步。

## 6.2 不增加树高地收缩

令 $c(A)$ 表示公式 $A$ 内的合取号数，原子取 $0$，且 $c(B\land D)=1+c(B)+c(D)$。对两个自然数组成的量，用字典序比较：先比第一项，第一项相等时再比第二项。这样一来，若首项严格减小，第二项变大也不妨碍调用归纳假设。

**定理 6.2（保高度收缩）。** 设 $D$ 是 $\mathcal S$ 中一棵 $\Gamma,A,A\Rightarrow C$ 的树。存在一棵仍只用 $\mathcal S$ 规则的 $\Gamma,A\Rightarrow C$ 的树，其高度不超过 $h(D)$。被合并的是指定的两份 $A$。

**证明。** 对 $(c(A),h(D))$ 按字典序归纳。若末步是初始式，左端唯一要保住的是后件原子的一份出现。若这原子就是 $A$，合并后仍留有一份；否则这两份不影响初始式。

若末步是 $\land R$，指定两份都出现在两个前提中。在各自高度较小的树上作收缩，再用 $\land R$ 拼接；收缩后的上下文仍相同，高度没有增加。若末步是 $\land L$ 且主公式不是被标出的两份之一，两份 $A$ 都作为旁项进入前提。先在较矮的前提树中收缩，再恢复原来的 $\land L$。

余下是 $\land L$ 以某一标记份为主公式的情形。写 $A=B\land E$，其前提为 $\Gamma,A,B,E\Rightarrow C$。在这个前提的树中用引理 6.1 把剩下的标记份 $A$ 拆开，得到
$$
\Gamma,B,E,B,E\Rightarrow C
$$
且高度不超过那棵前提树。现在各收缩一次两份 $B$、两份 $E$：两次都能用归纳假设，因为 $c(B),c(E)<c(A)$。即使 $B=E$，也是把所标的四份合并成两份，不应再删掉一份。得到 $\Gamma,B,E\Rightarrow C$ 后，接一次 $\land L$ 便得到所求。两次收缩都不增高，这最后一步的高度已经由旧树的末步付过，故总高度不增加。

**例题 6.3（各个分支拆的不是同一份）。** 取 $A=p\land q$。证明 $A,A\Rightarrow q\land p$ 时，可以在左支拆第一份 $A$ 得 $q$，在右支拆第二份 $A$ 得 $p$，最后用 $\land R$。两支各高 $1$，整树高 $2$。按定理 6.2 收缩，不是在两个分支里随便擦掉同一个位置。对每支来说，一份被拆过，另一份旁置；用引理 6.1 检查旁置份的拆分后，原子 $p,q$ 的双份可在初始式中收缩。各分支再合回一份 $A$，分别得到 $A\Rightarrow q$、$A\Rightarrow p$，于是 $A\Rightarrow q\land p$ 的替代树也高 $2$。

## 6.3 切公式是合取时，先改切的对象

**定理 6.4（一般合取切可容许）。** 任取 $\mathcal S$ 的公式 $A,C$ 和有限前件 $\Gamma,\Delta$。若存在无切推导 $D:\Gamma\Rightarrow A$、$E:\Delta,A\Rightarrow C$，则存在 $\Gamma,\Delta\Rightarrow C$ 的无切推导。切只从右树移去指定的一份 $A$。

**证明。** 对
$$
\bigl(c(A),\,h(D)+h(E)\bigr)
$$
按字典序归纳。首先处理初始式。

- 若 $D$ 是初始式，$A$ 是原子，$\Gamma$ 中至少有一份 $A$。在右树 $E$ 的每个节点添入从 $\Gamma$ 去掉一份 $A$ 得到的上下文，由命题 5.4 得 $\Gamma,\Delta\Rightarrow C$。
- 若 $E$ 是初始式，$C$ 是原子。若 $\Delta$ 本来就含 $C$，目标仍是初始式；否则那份指定的 $A$ 就是 $C$，给 $D$ 作弱化添入 $\Delta$ 即可。

接着处理切公式还不是末步主公式的情形。

- 若 $D$ 以 $\land L$ 结束，这步只改动左树的前件。先把 $D$ 的直接前提与原 $E$ 相切。切公式不变而左树较矮，可以用归纳假设；再把左树原来分开的两项合回。
- 若 $E$ 以 $\land R$ 结束，那份指定的 $A$ 在两个前提中都是旁项。分别将原 $D$ 与两个直接前提相切；两次高度和都严格下降。两支改写后前件都是 $\Gamma,\Delta$，所以重接 $\land R$。
- 若 $E$ 以 $\land L$ 结束，但其主公式不是指定的那份 $A$，则只在它的直接前提中对原旁置的 $A$ 作切。高度和下降；得到无切树后再恢复原来的 $\land L$。即便主公式也恰好写作 $A$，只要不是我们要切去的那一次出现，这一情形就适用。

剩下的只能是左树以 $\land R$ 合出 $A=B\land H$，右树以 $\land L$ 拆这一份 $A$。两棵树的直接前提已给出
$$
\Gamma\Rightarrow B,\qquad
\Gamma\Rightarrow H,\qquad
\Delta,B,H\Rightarrow C.
$$
先用第一棵树对第三棵树切 $B$，得到 $\Gamma,\Delta,H\Rightarrow C$；再用第二棵树对这棵新树切唯一指定的那份 $H$，得到 $\Gamma,\Gamma,\Delta\Rightarrow C$。两次都能调用归纳假设，因为 $B,H$ 的合取号数严格小于 $A$ 的。第二次右树即使比原 $E$ 更高，也不影响这一点。最后对 $\Gamma$ 的每次出现作一次定理 6.2 的收缩，就得到 $\Gamma,\Delta\Rightarrow C$：若某式在 $\Gamma$ 有 $k$ 份、在 $\Delta$ 有 $\ell$ 份，重数从 $2k+\ell$ 减到 $k+\ell$，并不把前件变成集合。

由于 $\mathcal S$ 只有前列三条规则，初始、旁置与双侧主公式三类情形覆盖了所有可能。这个证明不主张切的替代树仍与原树等高。

**推论 6.5（整棵树的切消去）。** 在 $\mathcal S$ 的三个规则外增添
$$
\frac{\Gamma\Rightarrow A\qquad\Delta,A\Rightarrow C}
     {\Gamma,\Delta\Rightarrow C}\;(\mathrm{Cut})
$$
后，任何含切树都有一棵端序列相同的 $\mathcal S$ 推导。

**证明。** 对原树的节点数归纳。初始式原样保留；末步为 $\land L$ 或 $\land R$ 时，先把更小的前提树换成无切树，保持相应前提序列，然后重接末步。末步是切时同样先处理它的两棵前提树，得到相同端序列的两棵无切树，再用定理 6.4。这里归纳比较的是原树上各部分的节点数，不是改造后的树有多大。

可对读 [Frank Pfenning，《Lecture Notes on Cut Elimination》](https://www.cs.cmu.edu/~crary/317-f24/lectures/10-cutelim.pdf#page=1) 中按切公式和证明结构归纳的做法。本章证明只针对第五章的合取演算，不把结论延伸到含蕴涵、析取或量词的其他规则表。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 取互异原子 $p,q$，令 $A=p\land q$。比较 $A,A\Rightarrow q\land p$ 与 $A,p,q\Rightarrow q\land p$ 的最小推导高度，并说明如何将引理 6.1 连用两次，从第一条到第二条，再取出右端的两个原子。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 设 $d(A)$ 为公式的树深度：原子取 $0$，合取取两个分量深度的最大值再加 $1$。对任意前件 $\Gamma$，构造 $\Gamma,A\Rightarrow A$ 的无切推导，高度不超过 $2d(A)$。给一个 $d(A)=1$ 时上界恰好达到的例子。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 令 $A=p\land p$。从左端恰有四份 $p$ 的初始式起步，给出一棵末步为 $\land L$ 的 $A,A\Rightarrow A$ 的树，再照定理 6.2 收缩。写出两次对 $p$ 的收缩前后的重数，说明最后为何还要留两份原子 $p$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 令 $p,q,r,s$ 互异，$\Gamma$ 为前件 $p\land r,q$。构造以 $\land R$ 结束的 $\Gamma\Rightarrow p\land q$，以及以拆开 $p\land q$ 结束的 $s,p\land q\Rightarrow q\land(p\land s)$。按定理 6.4 的主公式情形，写出两次较小切的端序列，并给出最终的无切树。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 取互异原子 $p,q$，令 $K=(p\land q)\land q$，$C=(p\land p)\land p$。用在 $p$ 上的切构造一个高度 $3$ 的 $K\Rightarrow C$ 推导。证明无切最小高度为 $4$。提示：选一条通往右端合取中较深的 $p$ 的分支，检查该分支同时需要多少左规则和右规则。

</div>
