# 第三十九章　几条方程互相调用，怎样消掉所有有守卫的自指

只会解一条最外层是方框的方程，还不足以处理两个方框各自读取对方的结果。不过求解其中一个时，其他未知量可以先作为普通参数保留；把求出的公式送回去，被保留的方程仍是最外层为方框的类型。再把一般公式中所有守卫入口编号，就能用同一套消元处理比单个方框更复杂的自指。

## 39.1 先解最后一条，别动其余自由参数

沿用[第三十八章](38_guarded_modal_substitution_and_box_fixed_points.md)。考虑未知命题变量 $p_1,\ldots,p_m$，外部参数另记为 $\bar q$。右端是一组最外面带方框的公式：
$$
 p_i\ \leftrightarrow\ \Box C_i(p_1,\ldots,p_m,\bar q),
 \qquad 1\le i\le m .
 \tag{39.1}
$$
各 $C_i$ 内部不必另带守卫。我们要构造不含原未知变量的 $B_i(\bar q)$，使同时替换后每条等价式都在 $\mathrm{GL}$ 中可证。

**命题 39.1（方框方程的同时消元）。** (39.1) 总有这种解，且可以只用原本允许的外部参数 $\bar q$。

**证明。** 对 $m$ 归纳。没有未知量时无事可作。若 $m\ge1$，固定其他未知量 $\bar p'=(p_1,\ldots,p_{m-1})$ 为参数，将定理 38.2 只用在最后一条的 $p_m$ 上，得到
$$
 D(\bar p',\bar q)=\Box C_m(\bar p',\top,\bar q),\qquad
 \mathrm{GL}\vdash D(\bar p',\bar q)
       \leftrightarrow\Box C_m(\bar p',D(\bar p',\bar q),\bar q).
 \tag{39.2}
$$
在前 $m-1$ 条里，用 $D$ 代替所有 $p_m$，没有改动这些式子的最外层方框；而且 $D$ 自身不含 $p_m$，所以消掉了一个未知量。归纳给剩余方程的解 $B_1,\ldots,B_{m-1}$。最后定义 $B_m=D(B_1,\ldots,B_{m-1},\bar q)$，则前 $m-1$ 条由归纳定义成立，最后一条由 (39.2) 对保留参数同时替换得到。没有引入新外部参数。$\square$

理论中的可证等价可以在更大的公式里逐项替换，包括方框内部：在有限框架上可证等价保证所有世界等值，再用引理 38.1 和完备性。因此这套消元不要求所有等式都在同一个世界作为临时假设使用。

## 39.2 把一般公式的守卫入口换成未知量

**定理 39.2（de Jongh–Sambin 不动点）。** 若模态公式 $A(p,\bar q)$ 在 $p$ 上有守卫，则存在只含外部参数 $\bar q$ 的公式 $B$，使
$$
 \mathrm{GL}\vdash B\leftrightarrow A(B,\bar q).
 \tag{39.3}
$$
这样的不动点在 $\mathrm{GL}$ 可证等价意义下唯一。

**证明。** 若 $p$ 未出现，直接取 $B=A$。否则在公式树上标出所有包含 $p$、且不位于另一只包含 $p$ 的方框内的方框子式。按出现编号 $\Box C_i(p,\bar q)$；它们互不嵌套，且由守卫条件，每个 $p$ 都在其中一个被标位置之内。用新原子 $z_i$ 代替整段 $\Box C_i$，得到不含 $p$ 的框架式 $E(\bar z,\bar q)$。于是原式可由把 $\Box C_i(p,\bar q)$ 同时填回各槽来复原。

对这些槽建立方程
$$
 z_i\ \leftrightarrow\ \Box C_i(E(\bar z,\bar q),\bar q).
 \tag{39.4}
$$
这里是在每个原 $C_i$ 里代入**同一个**候选整式 $E$，不能只代入单独的槽 $z_i$。由命题 39.1 求得只含 $\bar q$ 的解 $D_i$，再令 $B=E(\bar D,\bar q)$。于是 $D_i$ 与 $\Box C_i(B,\bar q)$ 可证等价；把这些等价式逐槽送回 $E$，给 $B$ 与 $A(B,\bar q)$ 的等价。唯一性由命题 38.3。$\square$

## 39.3 一个槽里仍要代入整个候选

例：$A(p,q)=q\lor\Box(p\land q)$。标出的一只方框产生 $E(z,q)=q\lor z$。槽方程为 $z\leftrightarrow\Box((q\lor z)\land q)$，右端按布尔吸收律等价于 $\Box q$。所以取
$$
 B=q\lor\Box q.
$$
复核时 $A(B,q)=q\lor\Box((q\lor\Box q)\land q)$，其方框内部仍由吸收律化为 $q$。这个例子把外层的 $q$ 与回填槽位区分开了：不应为少用一个字母就把已经存在的 $q$ 当成占位变量。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1** 用命题 39.1 解同时方程 $a\leftrightarrow\Box\neg b$、$b\leftrightarrow\Box\neg a$，先消去 $b$。说明为什么得到的两个解都可以化成 $\Box\bot$。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2** 对 $A(p,q)=\neg\Box(p\lor q)$ 标出一只方框，写出槽方程并求一般不动点。在一条两点严格链上取 $q$ 只在根为真，核对不动点两侧的真值。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3** 对 $A(p,q,r)=\Box(p\to q)\land\neg\Box(p\land r)$ 写出两个槽及对应方程，先消去由第二个方框得到的未知量。给出一个不含 $p$ 的不动点，并说明结果为何不依赖 $r$。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4** 重做 §39.3，但试着把外部变量 $q$ 也当作新槽来使用。写出这一误操作怎样抹去外部参数；构造两点框架与赋值区分被错误吸收参数后得到的候选 $\top$ 与正确候选 $q\lor\Box q$。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5** 设有一组方程 $p_i\leftrightarrow A_i(\bar p,\bar q)$，每个未知变量在每个右端的全部出现都被方框守卫，但右端不必以方框开头。证明这组方程也能求出仅含外部参数的同步解，并证明它在逐分量的可证等价意义下唯一。

</div>

[查看本章题解](SOLUTIONS.md#第三十九章)
