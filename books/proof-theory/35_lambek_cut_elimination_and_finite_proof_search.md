# 第三十五章　消切时不能挪动队列，怎样仍有有限的证明搜索

上一章的代数完备性允许借切割先证明一个中间引理。不过若把中间公式任意猜进搜索，分支可能一直长下去。要去掉切割而不偷偷改变前提次序，关键是跟着被切公式的那个出现走：遇到不是为它服务的规则，就沿唯一一条支路上移；在两侧都操作它时，再按它的构造把切割拆小。

## 35.1 上移只跟着一个被指定的出现

以下公式与规则沿用[第三十四章](34_lambek_ordered_contexts_and_residuated_models.md)。对两个无切推导 $\mathcal D:\Gamma\Rightarrow F$ 与 $\mathcal E:\Delta,F,\Theta\Rightarrow C$，记右侧的 $F$ 为指定出现；右边还可有其他同名公式，不能混用。设公式大小为语法树的结点数，证明高度为推导树的高度。

**引理 35.1（局部消切）。** 上述两个无切推导可合成为一个无切推导 $\Delta,\Gamma,\Theta\Rightarrow C$。

**证明第一步（上移）。** 对二元量「$F$ 的大小、两侧高度和」按字典序归纳。若 $\mathcal D$ 是恒等，原输入 $\Gamma$ 仅是 $F$，直接取 $\mathcal E$；若 $\mathcal E$ 是恒等，指定出现就是唯一前提，直接取 $\mathcal D$。

若 $\mathcal D$ 的末规则没有引入其结论 $F$，它必为左规则。结论 $F$ 来自唯一一个同样以后件 $F$ 作输出的前提（对两种除法左规则，这是第二个前提）。先把该前提与 $\mathcal E$ 切合，再在插入的片段内重做原左规则。新的待消切割保持公式大小而减少高度；原左规则的输入片段仍相邻，因为外来的前缀、后缀只加在整段片段的两端。

若 $\mathcal E$ 的末规则不以指定出现的 $F$ 为主要公式，则它在规则的前提里恰传到一处。对右乘积，位置处在左、右两个前提的上下文之一；对左除法，位置处在证明被要求的参数的上下文，或处在使用返回值的上下文之一；单前提规则的传递直接可见。在该前提的原位置先插入 $\Gamma$，再重做末规则。比如指定出现落在 $\Lambda$ 内的 $\backslash L$，只修正 $\Lambda\Rightarrow A$，第二支保持不动。拼接的次序不变，因此左除仍从左边取得参数，右除仍从右边取得参数。高度又严格降低。这两种上移都没有复制一个指定的切出现。剩下的情形只可能是两侧末规则都针对 $F$。

## 35.2 主要公式的四种拆法

**证明第二步（主要切割）。** 以下每个“切”都调用公式大小更小的归纳项，所以产生无切推导，而不是把待消切割堆在新树里。

- 若 $F=A\cdot B$，左侧最后是 $\Gamma_1\Rightarrow A$、$\Gamma_2\Rightarrow B$ 的乘积右，右侧从 $\Delta,A,B,\Theta\Rightarrow C$ 用乘积左。先把 $\Gamma_1$ 切入该右前提的 $A$，再把 $\Gamma_2$ 切入留下的 $B$，得到 $\Delta,\Gamma_1,\Gamma_2,\Theta\Rightarrow C$。
- 若 $F=A\backslash B$，左前提为 $A,\Gamma\Rightarrow B$；右边的左除规则用 $\Lambda\Rightarrow A$ 和 $\Delta,B,\Theta\Rightarrow C$，输入排列为 $\Delta,\Lambda,F,\Theta$。先用 $\Lambda\Rightarrow A$ 替换 $A,\Gamma\Rightarrow B$ 最左的 $A$，得到 $\Lambda,\Gamma\Rightarrow B$；再切入第二个右前提的 $B$，得到 $\Delta,\Lambda,\Gamma,\Theta\Rightarrow C$。
- 若 $F=B/A$，左前提改为 $\Gamma,A\Rightarrow B$，右边的右除规则给 $\Delta,F,\Lambda,\Theta$。按同一流程，$A$ 在 $\Gamma$ 的后面被替换，先得 $\Gamma,\Lambda\Rightarrow B$，再得 $\Delta,\Gamma,\Lambda,\Theta\Rightarrow C$。这里不能沿用左除时的次序。
- 若 $F=1$，左侧由空前提证明 $\Rightarrow1$，右侧以 $1L$ 插入该 $1$。直接保留右侧原来的 $\Delta,\Theta\Rightarrow C$ 即可。

若 $F$ 是原子，除了已处理的恒等，没有以原子为主要结论的引入规则，所以余下没有新的情形。两步合起来完成了局部消切的归纳。$\square$

**推论 35.2（消切与子公式性质）。** 每个可导相继式都有无切推导。这样的推导只使用末相继式中出现的公式及其子公式。

**证明。** 按带切推导树的高度归纳，先把各前提的推导改成无切推导；若末步是切割，应用引理 35.1，其他步原样重做。删去切割后，从结论倒查每条规则的前提，其公式要么原样传递，要么是某个主要公式的子公式（两个零前提规则无需回查）。沿树逐步倒查即得结论。$\square$

## 35.3 为什么这次反向搜索能停

定义相继式的重度为前提序列所有公式大小之和加后件大小，同名公式的不同出现分别计数。反向应用一条无切规则时，每个真正的前提都严格更轻。左右除的主要公式带有一个新的构造结点，且左规则的两个前提各只取其一部分；乘积拆开省去一个构造结点，删除 $1$ 省去一个单位结点。因而每条搜索支路的深度至多为起点重度。

对固定相继式，逆用 $\cdot R$ 只需试有限个切分点；逆用除法左规则，要先选一个主要公式出现，再在它相邻的正确一侧选有序连续段 $\Lambda$（可为空）。其他规则只有有限个选法。逐一搜索所有分支，在需要多前提的规则中全部前提都通过才接受；有限分支与严格递减的重度保证搜索终止。由推论 35.2，没有找到无切推导就是真的不可导。这是一个可判定性论证，不是说随手选第一个分段就能完成推导。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1** 假设无切地给出 $\Gamma,A\Rightarrow B$、$\Lambda\Rightarrow A$、$\Delta,B,\Theta\Rightarrow C$。用合适的除法左右规则构造以 $B/A$ 为主要公式的切割，再按引理 35.1 把它拆成两个更小的切割。明确写出中间结论的上下文次序。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2** 假设右推导末步为 $\backslash L$，其参数前提是 $\Lambda,F,\Omega\Rightarrow A$，另一前提是 $\Delta,B,\Theta\Rightarrow C$，指定的切出现位于参数段。若左推导给 $\Xi\Rightarrow F$，写出上移后的小切割和最后重做左除得到的结论。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3** 设 $A$ 为原子。用无切搜索判定 $\Rightarrow A/A$ 和 $\Rightarrow (A\backslash A)/A$。对于不可导者，除说明反向搜索为什么无法闭合，还用一份语言解释复核。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4** 在只有原子、$1$、乘积的片段，令一个公式的原子串由展开乘积并删去 $1$ 得到，上下文的串按次序拼接。证明这片段的相继式可导，当且仅当两边原子串相同；“可导”即使准许先猜带除法的切公式，结论也不变。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5** 给 $A,A\backslash B,A\Rightarrow B\cdot A$ 一份无切推导。对 $A,A,A\backslash B\Rightarrow B\cdot A$ 用语言模型判断是否可导，解释何处仅仅改变一个输入的顺序就破坏了结果。

</div>

[查看本章题解](SOLUTIONS.md#第三十五章)
