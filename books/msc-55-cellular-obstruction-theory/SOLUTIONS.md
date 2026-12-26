# 习题解答

## 第一章

<div data-mb-solution="co01-periodic-correction-answer" data-mb-for="co01-periodic-correction">

**解答 1.1。** $\widetilde\alpha(t)=a+mt+b\sin(2\pi t)$ 本身就是提升。两端值为 $a$、$a+m$，所以绕数为 $m$。把 $b$ 替换为 $(1-s)b$，其中 $s\in[0,1]$，得到

$$
H(t,s)=q(a+mt+(1-s)b\sin(2\pi t)).
$$

对每个 $s$，$H(0,s)=H(1,s)=q(a)$，所以它确是圆周映射的同伦。到了 $s=1$ 就是所求标准路。由定理 1.3，这条闭路可以填盘当且仅当 $m=0$。当 $m=0$ 时，例如可用下降到圆周上的提升 $\varphi(q(t))=a+b\sin(2\pi t)$ 并取 $G(rz)=q(r\varphi(z))$，在 $r=0$ 取 $1$。

</div>

<div data-mb-solution="co01-path-increment-answer" data-mb-for="co01-path-increment">

**解答 1.2。** 两条路的实数提升可取 $t/4$ 和 $-3t/4$。其增量分别为 $1/4$ 和 $-3/4$。虽然实数末值相差一，两末值都投到 $i$，因而可把正走的 $\alpha$ 和反走的 $\beta$ 接起来。反向 $\beta$ 的增量为 $3/4$，故闭路增量及绕数为 $1/4+3/4=1$。事实上反向提升从 $-3/4$ 到 $0$；整体加一，正好可在 $1/4$ 处接上 $\alpha$ 的提升，最终到达 $1$。

</div>

<div data-mb-solution="co01-product-winding-answer" data-mb-for="co01-product-winding">

**解答 1.3。** 第一因子的底映射 $(z-\tfrac12)/|z-\tfrac12|$ 可用把 $\tfrac12$ 缩到零的办法同伦到 $z\mapsto z$。分子在圆周上始终非零，因此绕数为 $1$。第二因子的底映射 $(z-2)/|z-2|$ 可在圆周上把 $z$ 的系数缩到零。在过程中 $|sz|\le1<2$，故分子也始终非零。极限为常值 $-1$，绕数为零。乘法和整次幂给出 $\operatorname{wind}(g)=3\cdot1+2\cdot0=3$。绕数非零，因而不能填盘。

</div>

<div data-mb-solution="co01-annulus-answer" data-mb-for="co01-annulus">

**解答 1.4。** 若有环域上的 $G$，则 $H(z,s)=G((1+s)z)$ 对 $z\in S^1$、$0\le s\le1$ 给出从 $g_1$ 到 $g_2$ 的同伦，因此绕数相等。这里两个圆都用 $z\in S^1$ 的逆时针参数。

反过来，若绕数相等，则 $g_2\overline{g_1}$ 的绕数为零。由定理 1.3，取连续 $\varphi:S^1\to\mathbb R$ 使 $q(\varphi)=g_2\overline{g_1}$。对 $1\le r\le2$ 及 $z\in S^1$，置

$$
G(rz)=g_1(z)q((r-1)\varphi(z)).
$$

环域上 $r,z$ 都是输入复数的连续函数，因此 $G$ 连续。$r=1$ 时给出 $g_1(z)$，$r=2$ 时给出 $g_2(z)$。故满足给定边界值。

</div>

<div data-mb-solution="co01-relative-basepoint-answer" data-mb-for="co01-relative-basepoint">

**解答 1.5。** 若存在所给的同伦，命题 1.2 立即给出绕数相等。若绕数相等，令 $v=h\overline g$，有 $\operatorname{wind}(v)=0$ 且 $v(1)=1$。从实数起值 $0$ 提升路径 $t\mapsto v(q(t))$。绕数为零说明它也在 $0$ 结束，所以这条提升下降为 $\varphi:S^1\to\mathbb R$，满足 $q(\varphi)=v$ 和 $\varphi(1)=0$。取 $H(z,s)=g(z)q(s\varphi(z))$，则 $H(\cdot,0)=g,H(\cdot,1)=h$，且对每个 $s$ 都有 $H(1,s)=1$。

</div>

## 第二章

<div data-mb-solution="co02-fixed-loop-answer" data-mb-for="co02-fixed-loop">

**解答 2.1。** 这里只有一个未给定的面，而唯一的边 $a$ 已在 $A$ 中。因此 $C^2(X,A;\mathbb Z)=\mathbb Z$，$C^1(X,A;\mathbb Z)=0$，相对障碍群是 $\mathbb Z$。按给定面方向，附着圈把 $a$ 正向经过三次，像的绕数为 $3m$，障碍类就是这个整数。它为零恰在 $m=0$ 时，亦即恰在这个条件下可以延拓。把 $a$ 的绕数改为 $m+1$ 会改变已给定的 $f$，因此它不能作为相对延拓中的边修正。

</div>

<div data-mb-solution="co02-degree-pair-answer" data-mb-for="co02-degree-pair">

**解答 2.2。** 唯一可改的边是 $a$，唯一待填的是给定的那个面。所以 $C^1$ 和 $C^2$ 都是 $\mathbb Z$，且 $\delta j=kj$。以面方向按 $a^k b^{-1}$ 读，若先令 $a$ 为常值，初始绕数为 $-m$。障碍群为 $\mathbb Z/k\mathbb Z$，此处表示商 $\mathbb Z/(k\mathbb Z)$，对 $k=0$ 就是 $\mathbb Z$。障碍类为 $-m+(k\mathbb Z)$。

若 $k\ne0$，可延拓当且仅当 $k$ 整除 $m$，届时取 $a$ 的绕数为 $m/k$ 即可。若 $k=0$，边界没有经过 $a$，因此可延拓当且仅当 $m=0$，届时 $a$ 可以有任意整数绕数。所有指定的绕数都可用 $t\mapsto z_0q(jt)$ 实现，其中 $z_0$ 是顶点的给定值，$j$ 是所选绕数。

</div>

<div data-mb-solution="co02-two-faces-answer" data-mb-for="co02-two-faces">

**解答 2.3。** 两面的绕数组成整数向量，单独把 $a$ 增加 $k$ 圈使两分量分别增加 $2k,3k$。所以障碍群是 $\mathbb Z^2/\mathbb Z(2,3)$。用线性函数

$$
\ell(x,y)=3x-2y
$$

给它一个整数坐标。这个函数在 $\mathbb Z^2$ 上满射，因为 $\ell(1,1)=1$。若 $\ell(x,y)=0$，则 $3x=2y$，由 $2,3$ 互素得 $x=2j,y=3j$；反向同样成立。所以商群在 $\ell$ 下确与 $\mathbb Z$ 同构。以 $a$ 为常值时，绕数向量是 $(-m,-n)$，其类对应整数 $-3m+2n$。因此延拓的条件为 $3m=2n$，这时 $m=2j,n=3j$，把 $a$ 绕 $j$ 圈即可同时填两个面。

</div>

<div data-mb-solution="co02-two-vertices-answer" data-mb-for="co02-two-vertices">

**解答 2.4。** 两条给定边在起点都取 $q(0)=1$。末端分别取 $q(1/4)$ 与 $q(-3/4)$，都等于 $i$，所以端点值相容。先令 $b(t)\mapsto q(t/4)$。两面的绕数分别为

$$
\Delta(a)-\Delta(b)=0,\qquad
\Delta(b)-\Delta(c)=1,
$$

这里的增量计算在给定的圆周值路径上。改动 $b$ 增加 $k$ 圈会使向量增加 $(-k,k)$。障碍群为 $\mathbb Z^2/\mathbb Z(-1,1)$，用两分量之和将它同构到 $\mathbb Z$，因为这个加法映射满射，核恰为 $\mathbb Z(-1,1)$。初始障碍的整数坐标为 $1$。任何允许的改动后这个和仍为 $1$，故两个绕数无法同时消去。

</div>

<div data-mb-solution="co02-commutator-answer" data-mb-for="co02-commutator">

**解答 2.5。** 骨架已全部在 $A$ 内，故两个问题都没有边修正，障碍群均为 $\mathbb Z$。第一种附着路的绕数为 $p+q-p-q=0$，所以任意给定映射都能延拓。第二种的绕数为 $p+q+p-q=2p$，只有 $p=0$ 时才能延拓。因此只要 $a$ 的给定绕数非零，第一种附着可以填完，第二种便会被这个固定的边界绕数阻拦。

</div>
