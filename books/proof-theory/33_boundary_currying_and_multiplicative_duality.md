# 第三十三章　把一个输入挪进输出，为什么只是改接边界

一份网可以有两个输入和一个输出。如果把其中一个输入推到输出那边，好像把「给了两样东西才得到结论」改成了「先给一样，得到一个还等着另一样的结果」。乍看像要重新写整份证明，但在乘法网上，抽走一个边界 par 根后就能看见三棵原来的公式树。重新给其中两棵加一个 par 根，原子匹配一条也不用动。本章将这个操作写成双射，并用接口的局部消切检验它与复合相容。

## 33.1 对偶会把映射方向倒转

仍用[第三十二章](32_unit_free_proof_net_category_and_tensor.md)的范畴。若 $f:A\to B$，其结论原为 $A^\perp,B$；将这两个指定边界的角色交换，就是映射 $f^\perp:B^\perp\to A^\perp$。这里 $(B^\perp)^\perp=B$，所有公式树和原子边实际未变，故切换仍正确。

**命题 33.1（对偶与复合）。** 有 $(f^\perp)^\perp=f$、$(1_A)^\perp=1_{A^\perp}$，且
$$
 (g\circ f)^\perp=f^\perp\circ g^\perp .
 \tag{33.1}
$$

**证明。** 两次交换角色回到原来次序；恒等网交换前后都按对应叶位置配对。两个复合的切接口都是 $B$ 与 $B^\perp$，取同样的两份图，所添叶切边完全一样；区别只在把哪一边的最终结论称为输入。消切按路径给出相同的配对，得到 (33.1)。

因此对 $f:A\to A'$、$g:B\to B'$，可以定义 $f\wp g:A\wp B\to A'\wp B'$ 为 $(f^\perp\otimes g^\perp)^\perp$。展开构造，它在输入的两棵对偶树上加一个张量根，在输出的两棵树上加一个 par 根；并排律由 (33.1) 与 (32.1) 传过来。写 $B\multimap C=B^\perp\wp C$，称其为本节的内部函式对象。

## 33.2 重新包装三处边界

**定理 33.2（乘法证明网的柯里化）。** 对任意公式 $A,B,C$，存在互逆的对应
$$
 \Lambda:\operatorname{Hom}(A\otimes B,C)
      \ \longleftrightarrow\
     \operatorname{Hom}(A,B\multimap C).
 \tag{33.2}
$$
对应前后，三个原有公式 $A^\perp,B^\perp,C$ 的原子匹配不变。

**证明。** 左侧映射的输入对偶根是 $A^\perp\wp B^\perp$。该边界 par 根在任一切换中只有一条邻边，删去它就从树上删掉一片叶；两子公式的出现都仍在，成为外部结论。故删根后，在三个外部结论上按其他 par 任意切换仍是树。现在新增一个 par 根，把 $B^\perp,C$ 包成 $B^\perp\wp C$；对这个新根任选一边保留，仍只向一棵树添一片叶，所以所得结构正确，这就是右侧映射。反向可删去输出 par 根，再在 $A^\perp,B^\perp$ 上恢复原来的输入根。两步始终不改任何原子边，故互逆。

## 33.3 重包装和接接口可以交换

**命题 33.3（对输入和输出的自然性）。** 对 $h:A\otimes B\to C$、$u:A'\to A$、$v:C\to C'$，有
$$
 \Lambda\bigl(h\circ(u\otimes1_B)\bigr)=\Lambda(h)\circ u,\qquad
 \Lambda(v\circ h)=(1_{B^\perp}\wp v)\circ\Lambda(h).
 \tag{33.3}
$$

**证明。** 看第一式左边。$u\otimes1_B$ 的输出张量和 $h$ 的输入 par 之间的切分成两条小切：一条在 $A,A^\perp$ 之间，一条在 $B,B^\perp$ 之间。经过 $1_B$ 的路径，只把 $h$ 的 $B^\perp$ 中各叶移到恒等网的对应外部叶；并不改变它们在整条路径上的配对关系。所以除了把外部的 $B^\perp,C$ 包进同一输出 par，真正的接线就是沿 $A$ 接 $u$。这与右边先重新包装 $h$ 再接 $u$ 得到相同的外部叶路径。

第二式右边在 $B^\perp\wp C$ 及其对偶 $B\otimes C^\perp$ 的根之间作切。拆开之后，一条切把 $h$ 的 $B^\perp$ 接入恒等网，另一条沿 $C$ 接入 $v$。恒等路径同样只把 $B^\perp$ 的各叶一一换名，沿 $C$ 的接线则与先做 $v\circ h$ 完全相同。最后两边都是同一输出 $B^\perp\wp C'$，并由相同的路径端点决定公理边，故成立。

在范畴论语言中，(33.2) 加上 (33.3) 说明固定 $B$ 后，$-\otimes B$ 与 $B\multimap-$ 形成伴随：前者的输出到 $C$ 的映射，与输入到后者的映射自然对应。这里起作用的只是两个可拆的边界 par，不需要另加一个单位公式。

## 33.4 由恒等得到求值

**推论 33.4（求值与柯里化的还原）。** 令
$$
 \operatorname{ev}_{B,C}
    =\Lambda^{-1}(1_{B\multimap C}):
      (B\multimap C)\otimes B\to C .
$$
则对任意 $f:A\to B\multimap C$，
$$
 \Lambda\bigl(\operatorname{ev}_{B,C}\circ(f\otimes1_B)\bigr)=f .
 \tag{33.4}
$$
特别地，若 $f=\Lambda(h)$，则括号内的映射正是 $h$。

**证明。** 对 $\operatorname{ev}_{B,C}$ 和 $f$ 应用 (33.3) 第一式，得到 $\Lambda(\operatorname{ev}_{B,C})\circ f=1_{B\multimap C}\circ f=f$。若 $f=\Lambda(h)$，由 $\Lambda$ 单射可把 (33.4) 还原为括号内的映射等于 $h$。这里的求值不是另设一条图规则，而是把恒等网的一次边界包装倒过来。

## 习题

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 取 $h=1_{p\otimes q}$，其中 $p,q$ 是不同名字的原子。写出 $\Lambda(h)$ 的两个外部结论及其原子匹配，再说明做逆操作后为什么得到恒等网。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对 $B=p,C=q$ 写出 $\operatorname{ev}_{p,q}$ 的两个外部结论。列出它的两条公理边，并用边界包装说明为何这是正确的网。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 将 (33.2) 连用两次，把从 $(A\otimes B)\otimes D$ 到 $C$ 的网变为从 $A$ 到 $B^\perp\wp(D^\perp\wp C)$ 的网。指出先移出 $B,D$ 中的哪一个，并描述所有原子位置怎样对应。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 在 $h=1_{p\otimes q}$ 的柯里化中，若去掉输入 par 后，误将 $q^\perp,C$ 用张量而不是 par 包起来，得到的图在哪一步失败？给出一个明确的圈。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 对 $f:A\to B\multimap C$，解释为什么 $\operatorname{ev}_{B,C}\circ(f\otimes1_B)$ 是唯一能柯里化成 $f$ 的网。不引用 (33.4) 的结论，直接用 (33.3) 与 (33.2) 推导唯一性。

</div>

[本章习题解答](SOLUTIONS.md#第三十三章)
