# 习题解答

## 第一章

[返回本章习题](01_information_partitions_and_multiagent_knowledge.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在 $11$，$a$ 的信息类是 $\{10,11\}$，所以 $K_ap$ 真，而 $q$ 在 $10$ 假，故 $K_aq$ 假。$b$ 的信息类是 $\{01,11\}$，所以 $K_bq$ 真，而 $p$ 在 $01$ 假，故 $K_bp$ 假。由于 $11$ 自己在 $a$ 的信息类中，$K_bp$ 在 $11$ 的假值已足以使 $K_aK_bp$ 在 $11$ 假。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 若 $R$ 自反，则 $Kp$ 在 $w$ 为真时，每个 $R[w]$ 的世界都满足 $p$，而 $w$ 本身属于 $R[w]$，故 $p$ 在 $w$ 为真。反过来，若有 $w$ 使 $w\notin R[w]$，设 $V(p)=R[w]$。这样 $Kp$ 在 $w$ 真，因为 $w$ 的全部邻点都在 $V(p)$ 中，但 $p$ 在 $w$ 假。这就使 $Kp\to p$ 在这一赋值下失败，故它的普遍成立要求自反性。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 若 $R$ 传递，且 $w$ 满足 $Kp$，任取 $wRv$。每当 $vRu$，传递性给出 $wRu$，所以 $p$ 在 $u$ 真。由此 $v$ 满足 $Kp$，而 $v$ 任取，所以 $w$ 满足 $KKp$。反之，若 $wRv$、$vRu$ 但 $wRu$ 不成立，取 $V(p)=R[w]$。$Kp$ 在 $w$ 真。由于 $u\notin V(p)$ 且 $vRu$，$Kp$ 在 $v$ 假，再由 $wRv$ 可知 $KKp$ 在 $w$ 假。普遍有效性因而推出传递性。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 在 $0$，沿 $b$ 边第一步只能留在 $0$，再沿 $a$ 边可到 $0$ 或 $1$，两处 $p$ 都真，所以 $K_bK_ap$ 真。若先沿 $a$ 再沿 $b$，可以走 $0R_a1R_b2$，而 $p$ 在 $2$ 假，故 $K_aK_bp$ 假。第一步所用的主体不同，就会改变第二步要检查的信息类。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 两个信息类的交是
$$
R_a[11]\cap R_b[11]=\{10,11\}\cap\{01,11\}=\{11\}.
$$
这唯一可能世界满足 $p\wedge q$，故 $D_{\{a,b\}}(p\wedge q)$ 真。$a$ 还允许 $10$，那里 $q$ 假，故 $K_a(p\wedge q)$ 假。$b$ 还允许 $01$，那里 $p$ 假，因此 $K_b(p\wedge q)$ 也假。

</div>

## 第二章

[返回本章习题](02_common_knowledge_paths_and_fixed_points.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** $X_1=F_A(W)=A=\{0,1\}$。$0$ 的群邻点是 $0,1$，都在 $X_1$ 中。$1$ 的群邻点包含 $2$，故 $1$ 被删去。$2$ 原本不在 $A$，所以 $X_2=\{0\}$。这时 $0$ 有邻点 $1$ 不在 $X_2$，故 $X_3=\varnothing$。由有限距离界，这是公共知识的真值集合。$0$ 到这一步才被删去，对应从 $0$ 两步到 $2$ 的反例。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 对 $G=\{a\}$，群边就是 $R_a$。零步终点 $w$ 属于 $R_a[w]$，因为 $R_a$ 自反。任何非零长度的 $a$-路径由传递性可缩为一条 $a$ 边，故每个有限路径终点也在 $R_a[w]$ 内。反过来，每个 $R_a[w]$ 的点都是一步终点。所以 $R_G^*[w]=R_a[w]$，两个算子检查的是同一批世界。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 忽略自环，群边连接 $0$ 与 $1$、$2$ 与 $3$、$3$ 与 $4$，且无别的跨点边。两个分量是 $\{0,1\}$ 与 $\{2,3,4\}$。第一个分量全部满足 $p$，第二个分量含 $3\notin V(p)$，所以 $C_{\{a,b\}}p$ 的真值集合恰为 $\{0,1\}$。从 $4$ 走一步 $4R_b3$ 就到失败世界。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 每个非自环步只跨一个相邻编号。因此零步、一步、两步都到不了 $3$，$E_G^0p,E_Gp,E_G^2p$ 在 $0$ 都真。三步可走 $0R_a1R_b2R_a3$，主体顺序为 $a,b,a$。它到达 $p$ 假的 $3$，所以 $E_G^3p$ 在 $0$ 假，且这已经是最早可能失败的层次。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 当 $A=W$ 时，$F_A(X)=B_G(X)$。若 $X$ 为不动点，则 $w\in X$ 推出 $R_G[w]\subseteq X$，故从 $X$ 中的任一点出发的整个连通分量都在 $X$，即 $X$ 是分量的并。反过来，若 $X$ 是分量的并，$X$ 内每点的邻点也在 $X$，所以 $X\subseteq B_G(X)$。又因 $R_G$ 自反，$w\in B_G(X)$ 推出 $w\in X$，得到反向包含。练习 2.3 的划分因此给出四个不动点
$$
\varnothing,\quad\{0,1\},\quad\{2,3,4\},\quad W.
$$

</div>

## 第三章

[返回本章习题](03_modal_depth_and_public_announcements.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 路径 $0R_a1R_b2R_a3$ 末端的 $p$ 假，所以 $K_aK_bK_ap$ 在 $0$ 假。任意三次只沿 $a$ 走，从 $0$ 开始都留在等价类 $\{0,1\}$，其中两点都满足 $p$，故 $K_aK_aK_ap$ 在 $0$ 真。相同的模态深度允许不同的主体次序，故能检查不同的终点。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 取 $E_{\{a,b\}}^{N-1}p$，把每个 $E_{\{a,b\}}$ 展开为两项知识的合取，就是基本认识公式。由命题 2.4，在至多 $N$ 个世界的模型中，它恰好检查所有可达世界。现在取编号 $0,\ldots,N$ 的交替链，让 $p$ 只在 $N$ 假。$0$ 到 $N$ 的距离为 $N$，所以 $E_{\{a,b\}}^{N-1}p$ 在 $0$ 真，但 $C_{\{a,b\}}p$ 假。这也覆盖 $N=1$ 的情形，此时基本公式只检查 $p$ 在起点的真值。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 公开宣告 $p$ 后，幸存世界为 $\{10,11\}$。$a$ 在 $11$ 的新信息类是 $\{10,11\}$，$b$ 的新信息类是 $\{11\}$。两个幸存世界都满足 $p$，所以 $C_{\{a,b\}}p$ 真。$10$ 仍沿着 $a$ 的边可达且不满足 $q$，所以 $C_{\{a,b\}}q$ 假。$b$ 只允许 $11$，那里 $q$ 真，故 $K_bq$ 真。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 在 $u$，$\theta$ 真，须实际求限制模型。幸存世界只有 $u$，此时 $K_ap$ 真，故更新后的 $\theta$ 假，而 $C_{\{a,b\}}p$ 真。所以在原世界 $u$，$[!\theta]\theta$ 为假，$[!\theta]C_{\{a,b\}}p$ 为真。原世界 $v$ 不满足 $p$，从而不满足 $\theta$，式 (3.1) 的前件为假，所以两个公开宣告式在 $v$ 都空真。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 若实际世界不满足 $p$，外层条件句即为真。若它满足 $p$，首次限制得到世界集 $V(p)$，在该模型中幸存世界的 $q$ 真值与原来相同。若实际世界不满足 $q$，内层条件句为真。最后若实际世界同时满足 $p,q$，两次宣告后的世界集是 $V(p)\cap V(q)$。原子真值在幸存点不变，故这个集合的每个世界都满足 $p\wedge q$，于是它在实际世界成为公共知识。所有情形都给出所述公开宣告式为真。

</div>
