# 第八章　经典命题证明怎样翻成直觉主义证明

第二章的反例说明，经典逻辑能证明的式子，并不都能原封不动地搬到直觉主义自然演绎里。可是“证明结论”与“证明否认这结论会导致矛盾”不是一回事。若允许系统地改写公式，还能不能保留经典证明中从假设到结论的关系？先解决命题情况：哪些公式本身就能消去双重否定，又能否让翻译得到的每个子式都具备这种性质？

## 8.1 双重否定什么时候确实可以消去

用 $\vdash_{\mathrm I}$ 表示第二章的命题自然演绎；$\vdash_{\mathrm C}$ 表示在它上面允许对任意公式使用从 $\neg\neg A$ 到 $A$ 的规则。$\neg A$ 仍是 $A\to\bot$。称 $B$ **稳定**，是指 $\vdash_{\mathrm I}\neg\neg B\to B$。这并不等同于 $B\vee\neg B$ 可证。

先记两个只用蕴涵规则的操作。由 $B$ 可推出 $\neg\neg B$，因为临时假设 $\neg B$ 会导致矛盾。若已知 $B\to C$，就能从 $\neg\neg B$ 推出 $\neg\neg C$：暂设 $\neg C$，与 $B\to C$ 合起来得到 $\neg B$，和 $\neg\neg B$ 矛盾。若 $C$ 稳定，第二个操作后还能得到 $C$。这几个操作也可在固定的共同假设上下文内使用。

**引理 8.1（稳定公式的构造）。** $\bot$ 和任意否定 $\neg B$ 稳定。两个稳定公式的合取稳定。若后件 $C$ 稳定，则蕴涵 $B\to C$ 稳定，不要求 $B$ 稳定。

**证明。** 对 $\neg\neg\bot$，将它用于恒成立的 $\bot\to\bot$ 即得 $\bot$。对 $\neg\neg\neg B$，暂设 $B$ 得 $\neg\neg B$，后者与这条三重否定冲突，解除 $B$ 得 $\neg B$。对合取，分别用两个投影把 $\neg\neg(B\wedge C)$ 转为 $\neg\neg B$、$\neg\neg C$，再用两者的稳定性。对蕴涵，给定 $\neg\neg(B\to C)$ 后暂设 $B$，此时有 $(B\to C)\to C$；用前述操作得到 $\neg\neg C$，再得 $C$ 并解除 $B$。证毕。

## 8.2 把能消去双重否定的结论放在每一步

记 $A^{\mathsf N}$ 为递归定义的公式：
$$
\begin{aligned}
p^{\mathsf N}&=\neg\neg p &&\text{（原子）},&
\bot^{\mathsf N}&=\bot,\\
(B\wedge C)^{\mathsf N}&=B^{\mathsf N}\wedge C^{\mathsf N},&
(B\to C)^{\mathsf N}&=B^{\mathsf N}\to C^{\mathsf N},\\
(B\vee C)^{\mathsf N}&=\neg\neg(B^{\mathsf N}\vee C^{\mathsf N}).
\end{aligned}
$$
由于否定是缩写，$(\neg B)^{\mathsf N}=\neg B^{\mathsf N}$。原子与析取加双重否定，其余照结构递归。也可以把最后一行写成 $\neg(\neg B^{\mathsf N}\wedge\neg C^{\mathsf N})$，因为 $\neg(D\vee E)$ 在第二章的演绎中等价于 $\neg D\wedge\neg E$。这是一种 Gödel–Gentzen 负翻译，具体的双重否定写法可对照 [Avigad 的逻辑与计算讲义 §8.5](https://www.andrew.cmu.edu/user/avigad/Teaching/landc_notes.pdf#page=116)。

**定理 8.2（证明的命题负翻译）。** 每个 $A^{\mathsf N}$ 都稳定。若 $\Gamma\vdash_{\mathrm C}A$，则 $\Gamma^{\mathsf N}\vdash_{\mathrm I}A^{\mathsf N}$，其中 $\Gamma^{\mathsf N}=\{B^{\mathsf N}:B\in\Gamma\}$。而在经典演绎中 $A^{\mathsf N}$ 与 $A$ 双向可推。

**证明。** 稳定性按公式结构归纳。原子与析取的译式本身都是否定公式 $\neg(\neg D)$；合取、蕴涵和 $\bot$ 则套用引理 8.1。经典等价性也按公式结构归纳：经典可消去所有递归新增的双重否定，子式的双向推导可用相应联结词的引入和消去规则传到整体。特别对蕴涵，用一个方向的前件转换和另一个方向的后件转换，即可得到所需方向；交换两边可得反向。

对经典推导按树高归纳。假设、合取、蕴涵与 $\bot$ 消去按译后的判断直接重接。析取引入在译后先得到 $B^{\mathsf N}\vee C^{\mathsf N}$，再引入双重否定。若最后是析取消去，从两个译后分支，在同一外部假设下得到从 $B^{\mathsf N}$ 或从 $C^{\mathsf N}$ 到 $D^{\mathsf N}$ 的推导。暂设普通的 $B^{\mathsf N}\vee C^{\mathsf N}$，用直觉主义析取消去得到 $D^{\mathsf N}$；解除这个暂设，即得到从普通析取到 $D^{\mathsf N}$ 的蕴涵。翻译后的主支提供的是普通析取的双重否定，用 §8.1 的操作和 $D^{\mathsf N}$ 的稳定性即可推出 $D^{\mathsf N}$。最后，若原树用经典双重否定消去，译后的前提是 $\neg\neg A^{\mathsf N}$，由其稳定性得到 $A^{\mathsf N}$。这覆盖全部规则。证毕。

例如排中式 $p\vee\neg p$ 翻成 $\neg\neg(\neg\neg p\vee\neg\neg\neg p)$；没有得到未加外层否定的析取。在分叉信息模型中，甚至未加外层否定的译后两支都可能尚不能选出，见练习 8.2。

## 8.3 命题逻辑其实可以只在最外层加双重否定

**命题 8.3（命题里的两种写法等价）。** 对所有命题式 $A$，直觉主义逻辑可双向推出 $A^{\mathsf N}$ 与 $\neg\neg A$。因此
$$
\vdash_{\mathrm C}A\quad\Longleftrightarrow\quad\vdash_{\mathrm I}\neg\neg A .
$$
最后这条等价是 Glivenko 定理。

**证明。** 对递归定义归纳。原子是定义；$\bot$ 的情形用稳定性及双重否定引入。对合取，$\neg\neg(B\wedge C)$ 可分别投影为 $\neg\neg B$、$\neg\neg C$。反向时，假设 $\neg(B\wedge C)$；由暂设 $B$ 可推出 $\neg C$，与 $\neg\neg C$ 矛盾，故得 $\neg B$，又与 $\neg\neg B$ 矛盾。由此把两个子式的双重否定并回合取的双重否定。

对析取，$B\vee C$ 可推出 $\neg\neg B\vee\neg\neg C$，可将这一蕴涵提升到双重否定之下。反向，若 $\neg(B\vee C)$，则同有 $\neg B$、$\neg C$；因而 $\neg\neg B\vee\neg\neg C$ 的任一支都会矛盾，所以它的双重否定也与此假设不相容。

对蕴涵，若 $\neg\neg(B\to C)$ 且 $\neg\neg B$，暂设 $\neg C$，任一 $B\to C$ 都会与它合成 $\neg B$，因此可否定 $B\to C$，矛盾。故 $\neg\neg B\to\neg\neg C$。反向，设已有 $f:\neg\neg B\to\neg\neg C$，暂设 $\neg(B\to C)$。这条否定给出 $\neg C$（一旦有 $C$，即可略去 $B$ 得 $B\to C$），也给出 $\neg\neg B$（一旦有 $\neg B$，可由 $B$ 导出矛盾再推出 $C$）。于是 $f$ 给出 $\neg\neg C$，发生矛盾，得 $\neg\neg(B\to C)$。各联结词下可用归纳等价把子式互换，完成命题结构归纳。

由定理 8.2，经典定理的译式可在直觉主义逻辑中证明，再用上述等价得到 $\neg\neg A$。反向因为经典也接受该证明，且可消去外层双重否定。证毕。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1**　只用直觉主义规则证明 $\neg\neg\neg A\leftrightarrow\neg A$，再给出从 $\neg\neg A\wedge\neg\neg B$ 推出 $\neg\neg(A\wedge B)$ 的逐步假设解除。这里双向箭头表示两向蕴涵的合取。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2**　令 $P=\neg\neg p$。直接证明 $\neg\neg(P\vee\neg P)$ 无须经典规则，再用一个根下分出两个极大点的模型反驳 $P\vee\neg P$。检查根处两个分支的式子为何都不迫真。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3**　写出 Peirce 式 $((p\to q)\to p)\to p$ 的译式，并不用定理 8.2，直接通过稳定的后件构造一棵直觉主义推导。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4**　不用负翻译，仅用第三章有限反模型性质与极大世界的二值计算，证明：对有限 $\Gamma$，若 $\Gamma\vdash_{\mathrm C}A$，则 $\Gamma\vdash_{\mathrm I}\neg\neg A$。再解释 $\Gamma$ 任意时怎样用有限支持得到相同结论。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5**　用一个公式证明“稳定”不等于“可以证明该公式或其否定的析取”：要求先给出稳定性的直觉主义推导，再给不满足析取的 Kripke 模型。

</div>
