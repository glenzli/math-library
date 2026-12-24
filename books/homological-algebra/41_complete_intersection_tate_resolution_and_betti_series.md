# 第四十一章　给 Koszul 关系接上偶次生成元

设一个商环由 $e$ 个坐标和 $c$ 条相互独立的方程给出，每条方程从二次项或更高次开始。坐标给出对剩余域的一次生成元；可它们的 Koszul 复形在这个商环里不再正合。失去的正合性恰由那 $c$ 条方程解释。向每条方程添加一个偶次的无穷塔，即可得到最小自由分解，并一次读出所有 Betti 数。

## 41.1 正则列的商让哪些闭链留下来

取交换 Noether 局部环 $(Q,\mathfrak n,k)$，假定 $\mathfrak n=(x_1,\dots,x_e)$，且这列生成元是正则列。再取 $Q$ 中的正则列 $f_1,\dots,f_c$，设 $R=Q/(f_1,\dots,f_c)$；本章的**最小性**结论另外要求 $f_j\in\mathfrak n^2$。对本节的同调计算，只需 $f_j\in\mathfrak n$。写
$$
 f_j=\sum_{i=1}^e a_{ji}x_i .
$$
当 $f_j\in\mathfrak n^2$ 时可选 $a_{ji}\in\mathfrak n$，因为 $\mathfrak n^2=\sum_i x_i\mathfrak n$。空列也允许；此时不添相应生成元。以下上横线表示到 $R$ 的像。

令 $K_Q(x)$ 为以 $\xi_i$ 为一次生成元的 Koszul 外代数复形，$\partial \xi_i=x_i$；其微分按有符号乘法法则延拓。记 $K_Q(f)$ 的一次生成元为 $\eta_j$。正则列的 Koszul 复形在正次无同调：加入一项时，新复形是旧复形上乘该项的映射锥，归纳使用第零次同调商上的非零因子条件和锥长正合列，即得第零次同调为新商环且正次为零。于是 $K_Q(x)\to k$ 和 $K_Q(f)\to R$ 都是自由分解。

**引理 41.1（方程的 Koszul 同调为外代数）。** 设 $K=R\otimes_Q K_Q(x)$，记 $z_j=\sum_i\bar a_{ji}\xi_i$。则 $z_j$ 是闭链，$H_*(K)$ 是 $k$ 上以 $[z_1],\dots,[z_c]$ 为一次生成元的外代数。

**证明。** $\partial z_j=\bar f_j=0$。考察 $K_Q(x)\otimes_Q K_Q(f)$，它分别投影到 $K$ 和 $k\otimes_QK_Q(f)$。这两条投影诱导同调同构：用未取增广的那一侧的次数给总复形过滤；每一层只是在该侧的一个有限自由模上张量另一侧的增广，同调同构已知。有限次应用短正合列的同调长正合列，就得到总复形的断言。投影又都保持带符号的乘法。两个像的符号可以直接核对：总复形中
$$
 \sum_i a_{ji}\xi_i\otimes1-1\otimes\eta_j
$$
是闭链，两个像分别是 $z_j$ 与 $-\eta_j$。后一侧是以 $\eta_j$ 为基的外代数、微分为零，因为 $f_j\in\mathfrak n$。因此 $z_j$ 的类给出所述外代数基。证明没有除以任何整数，在特征二同样成立。

## 41.2 为何要用除幂，而不是多项式的普通幂

对每个方程引入二次符号 $\gamma_j$。记 $\gamma_j^{[r]}$ 为**除幂基符号**，次数 $2r$，并置 $\gamma_j^{[0]}=1$。先只需把所有乘积 $\gamma^{[\mathbf r]}=\prod_j\gamma_j^{[r_j]}$ 看成自由基，不从普通幂除以阶乘。给 $K\otimes_R\Gamma_R(\gamma_1,\dots,\gamma_c)$ 定义微分
$$
 D(u\gamma^{[\mathbf r]})
 =(\partial u)\gamma^{[\mathbf r]}
   +(-1)^{|u|}\sum_{j:r_j>0}u z_j\gamma^{[\mathbf r-\mathbf e_j]},
 \tag{41.1}
$$
其中 $\mathbf e_j$ 是第 $j$ 个单位多重指标，$u$ 是齐次 Koszul 元素。分解 $D=\partial+\Delta$。由于 $\partial z_j=0$，$\partial \Delta+\Delta\partial=0$；在 $\Delta^2$ 中每个同指标项含 $z_j^2=0$，不同指标的两项含 $z_jz_\ell+z_\ell z_j=0$。所以 $D^2=0$，这里的平方为零使用的是外代数关系，而不是特征不为二的假设。若按普通多项式幂写莱布尼茨法则，$D(\gamma^r)$ 会有系数 $r$；该系数在正特征中可能为零，而 (41.1) 每一级的系数始终为一。

**定理 41.2（剩余域的显式 Tate 分解）。** 配以 $R\to k$ 的增广，(41.1) 给出 $k$ 的自由分解。若所有 $f_j\in\mathfrak n^2$，并选 $a_{ji}\in\mathfrak n$，则该分解最小。

**证明。** 其第零次同调是 $R/(\bar x_1,\dots,\bar x_e)=k$。为证正次正合性，按除幂总数 $q=\sum_j r_j$ 分层，单独的 $\partial$ 保持 $q$，$\Delta$ 降低 $q$ 一。在 $\partial$ 的同调上，第二部分成为
$$
 \bigwedge_k([z_1],\dots,[z_c])\otimes_k\Gamma_k(\gamma_1,\dots,\gamma_c),
 \qquad \gamma_j^{[r]}\longmapsto [z_j]\gamma_j^{[r-1]} .
$$
这是 $c$ 个单方程复形的张量积，符号由 (41.1) 给出。单方程复形除了次数零的 $k$，其余是成对的 $\gamma_j^{[r]}\mapsto [z_j]\gamma_j^{[r-1]}$（$r\ge1$），每对是恒等系数的可缩二项块；在张量积中，任何有可缩因子的直和块也可缩，因为该因子的同伦与其他因子的微分按总复形符号相消。因此这一步的同调集中在总次数零。

为看清这确实使原复形正合，设 $w$ 是总次数 $n>0$ 的 $D$-闭元素，最高除幂数为 $q$，最高分量为 $w_q$。有 $\partial w_q=0$，且 $\Delta w_q$ 在 $\partial$-同调中为零，因为下一层满足 $\Delta w_q+\partial w_{q-1}=0$；$q=0$ 时 $\Delta w_0=0$。由上一段的正合性，存在总次数 $n+1$、除幂数 $q+1$ 的 $\partial$-闭元素 $v$，使得 $w_q-\Delta v=\partial a$，这里可取 $a$ 的除幂数为 $q$。可以只取这一层的 $v$，因为 $\Delta$ 恰降一层。减去 $D(v+a)$ 消去 $w_q$，且不产生更高层，因为 $\partial v=0$。层数是非负整数，因此有限次后消完，$w$ 是边界。

最后，Koszul 微分的条目是 $\bar x_i$，第二部分的条目是 $\bar a_{ji}$ 加上基的符号。最小情形中它们都含于 $\mathfrak m=\mathfrak nR$，所以可用定理 40.4。此构造与公式的原始出处为 [John Tate 的局部环同调论文，定理 6](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-1/issue-1/Homology-of-Noetherian-rings-and-local-rings/10.1215/ijm/1255378502.pdf#page=10)。

## 41.3 一个幂级数记录所有自由秩

**推论 41.3（完全交的 Betti 级数）。** 在上述最小情形下，$P_k^R(t)=\sum_{n\ge0}\beta_n^R(k)t^n$ 满足
$$
 P_k^R(t)=\frac{(1+t)^e}{(1-t^2)^c}.
 \tag{41.2}
$$
特别地，$\beta_1=e$、$\beta_2=\binom e2+c$。若 $c=1$，则 $\beta_n=2^{e-1}$ 对所有 $n\ge e-1$ 成立。

**证明。** 每个 $\xi_i$ 可以取或不取，贡献 $1+t$；每个除幂塔为 $1+t^2+t^4+\cdots$。相乘便逐项数出次数固定的自由基。最小性使该计数等于 Betti 数。$c=1$ 时必有 $e\ge1$，因为 $e=0$ 表示 $Q$ 是域，$\mathfrak n$ 里没有正则元素。于是 (41.2) 化为 $(1+t)^{e-1}/(1-t)$，从次数 $e-1$ 起，系数就是前者所有系数之和。

例如在 $k[[x,y]]/(x^2,y^3)$，$x^2$ 是非零因子，$y^3$ 在模掉 $x^2$ 后仍单射（在 $k[[y]]$ 的基 $1,x$ 上逐项看）。这里两条方程给出 $\bar x\xi_x$ 和 $\bar y^2\xi_y$。级数为 $(1-t)^{-2}$，所以最小分解的秩依次为 $1,2,3,\dots$。环虽然是有限长的，剩余域的最小自由分解却永远不会停。这里证明的是给定正则列呈示下的精确公式，不借它断言一般局部环的完全交判别。

## 习题

<div data-mb-exercise="ch41-ex01">

取 $R=k[[x,y,z]]/(x^3)$。列出 Tate 分解中次数二的基和 $D_2$ 矩阵的四列，并求前六个 Betti 数。

</div>

<div data-mb-exercise="ch41-ex02">

取 $R=k[[x,y]]/(x^2,y^3)$。用对应于 $x^2,y^3$ 的两个除幂符号列出次数三的基，并给出四个向量的微分。用 (41.1) 直接复算这些列的 $D^2$ 为零。

</div>

<div data-mb-exercise="ch41-ex03">

改取 $Q=k[[x,y]]$、$R=Q/(x)$。仍按 (41.1) 构造；找出全部非最小的单位块，说明消去以后留下哪个分解，并计算 $\beta_0,\beta_1,\beta_2$。

</div>

<div data-mb-exercise="ch41-ex04">

在 $R=k[[x,y]]/(xy)$ 中，一次关系可用 $z_1=y\xi_x$，也可用 $z_1'=x\xi_y$。记两种除幂符号为 $\gamma,\gamma'$。写出固定 Koszul 元素并连接两种分解的链同构；可以尝试在 $\gamma'^{[r]}$ 的像上加入 $\xi_x\xi_y$ 乘一个低一级的除幂。

</div>

<div data-mb-exercise="ch41-ex05">

令 $R=k[x,y]/(x,y)^2$。从最小分解的关系模出发，证明 $\beta_n^R(k)=2^n$。若仅用 $\beta_1,\beta_2$ 往 (41.2) 里填 $e,c$，第三次会差多少？为何这不与推论矛盾？

</div>
