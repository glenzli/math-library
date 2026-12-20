# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由定义 1.2，每个定位点 $p$ 盖住 $p$ 与 $p+2$，列号按模 8 计算。从 $0,2,5,6$ 出发，第二格分别是 $2,4,7,0$，所以
$$
\delta_B(A)=\{0,2,4,5,6,7\}.
$$
因为印迹包含定位点，腐蚀只须检查 $A$ 中的四格。这四个候选点的第二格中，2 和 0 在 $A$ 内，4 和 7 不在 $A$ 内。因此
$$
\varepsilon_B(A)=\{0,6\},
\qquad
\gamma_B(A)=\{0,2\}\cup\{6,0\}=\{0,2,6\}.
$$
错误的倒查把 $A$ 与其中各列号减去 2 所得的 $\{6,0,3,4\}$ 取并，得到 $\{0,2,3,4,5,6\}$。与正确结果比较，多判亮了 3，漏掉了 7。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 两个充要条件都是 $0\in B$。若 $0\in B$，则每份印迹 $p+B$ 都含 $p$。所以每个 $p\in A$ 都会被自己的印迹盖到；而每个能把印迹完整放入 $A$ 的定位点，也必定属于 $A$。这按定义 1.2 给出两条所求包含。

对膨胀的必要性，取 $A=\{0\}$。此时 $\delta_B(A)=B$，若原点被保留，就有 $0\in B$。对腐蚀的必要性，取 $A=B$。因为 $0+B=B$，所以 $0\in\varepsilon_B(B)$。若 $\varepsilon_B(B)\subseteq B$，就有 $0\in B$。这个检验也适用于 $B=\varnothing$。

若 $B=\varnothing$，定义 1.2 给出 $\varepsilon_B(A)=G$，而 $\delta_B(G)=\varnothing$，故 $\gamma_B(A)=\varnothing$。若 $B=\{b\}$，则 $p\in\varepsilon_B(A)$ 当且仅当 $p+b\in A$，所以
$$
\varepsilon_B(A)=\{a-b:a\in A\}.
$$
再膨胀会把这些点各加回 $b$，由定义 1.6 得 $\gamma_B(A)=A$。两步合起来还原了所有亮格，尽管单独一步未必保留它们的位置。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 对任意 $U\subseteq G$，由命题 1.4，
$$
\begin{aligned}
\delta_B(A\cup C)\subseteq U
&\Longleftrightarrow A\cup C\subseteq\varepsilon_B(U)\\
&\Longleftrightarrow A\subseteq\varepsilon_B(U)\ \text{且}\ C\subseteq\varepsilon_B(U)\\
&\Longleftrightarrow \delta_B(A)\cup\delta_B(C)\subseteq U.
\end{aligned}
$$
分别把 $U$ 取成 $\delta_B(A\cup C)$ 和 $\delta_B(A)\cup\delta_B(C)$，得到两个方向的包含，故第一式成立。

同样，对任意 $T\subseteq G$，
$$
\begin{aligned}
T\subseteq\varepsilon_B(A\cap C)
&\Longleftrightarrow \delta_B(T)\subseteq A\cap C\\
&\Longleftrightarrow \delta_B(T)\subseteq A\ \text{且}\ \delta_B(T)\subseteq C\\
&\Longleftrightarrow T\subseteq\varepsilon_B(A)\cap\varepsilon_B(C).
\end{aligned}
$$
分别取 $T=\varepsilon_B(A\cap C)$ 和 $T=\varepsilon_B(A)\cap\varepsilon_B(C)$，得到互相包含，故第二式也成立。

反例取 $1\times 4$ 周期网格，用列号表示位置，令 $B=\{0,1\}$、$A=\{0\}$、$C=\{1\}$。按定义 1.2，
$$
\delta_B(A\cap C)=\varnothing,
\qquad
\delta_B(A)\cap\delta_B(C)=\{0,1\}\cap\{1,2\}=\{1\}.
$$
没有一份两格印迹能完整放入 $A$ 或 $C$，所以 $\varepsilon_B(A)\cup\varepsilon_B(C)=\varnothing$。但从 0 出发的印迹是 $\{0,1\}=A\cup C$，因此 $0\in\varepsilon_B(A\cup C)$。两条换过并、交的等式都失败。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 若 $\gamma_B(A)=A$，取 $T=\varepsilon_B(A)$，定义 1.6 直接给出 $A=\delta_B(T)$。反之，若 $A=\delta_B(T)$，命题 1.5 的第一条给出 $T\subseteq\varepsilon_B(A)$。再用命题 1.4 中膨胀的单调性，得到
$$
A=\delta_B(T)\subseteq\delta_B(\varepsilon_B(A))=\gamma_B(A).
$$
由命题 1.7 的不扩张性，$\gamma_B(A)\subseteq A$，故 $\gamma_B(A)=A$。

最后，命题 1.7 的不扩张性和幂等性说明，$\gamma_B(A)$ 本身就是一个包含于 $A$ 且开运算后不变的集合。若另一个集合 $C$ 也满足这两个条件，则由同一命题的单调性，
$$
C=\gamma_B(C)\subseteq\gamma_B(A).
$$
因此 $\gamma_B(A)$ 包含每一个候选集合，正是所求的最大集合。若 $B=\varnothing$，只有空集能写成 $\delta_B(T)$，此时最大集合也是空集，并无例外。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记 $T=\varepsilon_S^0(Y)$。按定义 1.9，每个 $p\in T$ 都满足 $p+S\subseteq Y\subseteq W$。所以对这些定位点，裁剪没有删去任何格，且
$$
H(Y)=\bigcup_{p\in T}(p+S)\subseteq Y.
$$
对每个 $p\in T$，其完整印迹 $p+S$ 都已并入 $H(Y)$，故 $p\in\varepsilon_S^0(H(Y))$。反过来，若 $p\in\varepsilon_S^0(H(Y))$，就有 $p+S\subseteq H(Y)\subseteq Y$，故 $p\in T$。这证明两次选出的定位点集合相同，即 $\varepsilon_S^0(H(Y))=T$。从同一定位点集合做裁剪膨胀，得到
$$
H(H(Y))=\delta_S^{\mathrm{c}}(T)=H(Y).
$$
这里起作用的是：第一遍被选中的印迹都完整地留在结果里。证明没有要求裁剪膨胀与补背景腐蚀满足伴随式。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按定义 2.1，角点的两对非零偏移都被删去，四个角点原值不变。上、下边中点只保留水平方向的一对偏移，中值分别来自 $(1,8,2)$ 和 $(3,9,4)$，为 $2$ 和 $4$。左、右边中点只保留竖直方向的一对偏移，中值分别来自 $(1,6,3)$ 和 $(2,7,4)$，为 $3$ 和 $4$。中心的五个样本排成 $0,6,7,8,9$，中值为 $7$。因此
$$
Mf=\begin{pmatrix}
1&2&2\\
3&7&4\\
3&4&4
\end{pmatrix}.
$$
另一方面，$U_4(f)=\{(1,2),(2,1),(2,3),(3,2),(3,3)\}$。角点中只有 $(3,3)$ 亮；上、下、左、右边中点的亮票数依次为 $1,2,1,2$，所以下、右边中点输出亮。中心有四票亮，超过五票的一半。因此
$$
Q(U_4(f))=\{(2,2),(2,3),(3,2),(3,3)\}.
$$
这正是结果矩阵中灰度不小于 $4$ 的位置，与命题 2.7 一致。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 固定 $x$，写 $n_x=|W_x|$，将原灰度按定义 2.2 排成 $a_1\le\cdots\le a_{n_x}$。若 $\varphi$ 非减，则 $\varphi(a_1),\ldots,\varphi(a_{n_x})$ 已经是变换后样本的非降排列，第 $k_x$ 项正是 $\varphi(a_{k_x})$。这在每个 $x$ 都成立，故 $R_k(\varphi\circ f)=\varphi\circ(R_k f)$。即使变换后出现新的相等项，也不影响这个排列。

若 $\varphi$ 非增，则应从 $\varphi(a_{n_x})$ 开始反向排列。变换后排第 $k_x$ 的值是 $\varphi(a_{n_x+1-k_x})$。因此令 $\widetilde k_x=n_x+1-k_x$，就有 $R_k(\varphi\circ f)=\varphi\circ(R_{\widetilde k}f)$。中值的秩 $k_x=r_x+1$ 在反向后不变，因为 $n_x=2r_x+1$。所以无论 $\varphi$ 非减还是非增，都有 $M(\varphi\circ f)=\varphi\circ(Mf)$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 令 $\varepsilon=\max_{x\in X}|f(x)-g(x)|$。这个最大值存在，因为 $X$ 非空且有限。逐点有 $g-\varepsilon\le f\le g+\varepsilon$。给窗口内每个数加同一个常数不会改变其非降次序，所以由定义 2.2，$M(g+c)=Mg+c$ 对任意实常数 $c$ 成立。再用命题 2.5 的单调性，得到
$$
Mg-\varepsilon\le Mf\le Mg+\varepsilon.
$$
因此每个位置的输出差的绝对值都不超过 $\varepsilon$，取最大值得所求不等式。

常数 $1$ 不能缩小。取 $f$ 恒为 $0$、$g$ 恒为 $1$。每个窗口非空，滤波后两幅图仍分别恒为 $0$ 和 $1$，所以不等式两侧都等于 $1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 由 $f\le f\vee g$、$g\le f\vee g$，对同一组窗口应用命题 2.5，得到 $Mf$ 和 $Mg$ 都不超过 $M(f\vee g)$。逐点取最大值即得第一式。类似地，$f\wedge g$ 同时不超过 $f$ 和 $g$，所以 $M(f\wedge g)$ 同时不超过 $Mf$ 和 $Mg$。逐点取最小值即得第二式。

取 $X=\{1,2,3\}$、$B=\{-1,0,1\}$。两个端点各只看自身，中间位置看整幅图。令 $f=(1,0,0)$，$g=(0,0,1)$。两幅图各只有一票亮，中间值均保持为 $0$，所以 $Mf\vee Mg=(1,0,1)$；但 $f\vee g=(1,0,1)$ 有两票亮，故 $M(f\vee g)=(1,1,1)$。第一式在中间严格成立。

对第二式取 $f=(0,1,1)$、$g=(1,1,0)$。两幅图各有两票亮，中间值均保持为 $1$，故 $Mf\wedge Mg=(0,1,0)$；但 $f\wedge g=(0,1,0)$ 只有一票亮，故 $M(f\wedge g)=(0,0,0)$。第二式也在中间严格成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 恰好 $1\le n\le 4$ 时幂等。先看二值图。$n=1,2$ 时每个窗口都只含中心。$n=3$ 时只有中间值可能改变：两端相同，中间一次就变为端点的值；两端不同，中间的原值总能与其中一个端点组成多数，因此不变。这两种情形下，第二遍都不再改动。

当 $n=4$ 时，把图写作 $(a,b,c,d)$。记 $b\wedge c=\min(b,c)$、$b\vee c=\max(b,c)$。按定义 2.6，三个二值样本中若已有一个是 $0$，另两个都为 $1$ 才判亮；若已有一个是 $1$，另两个有一个为 $1$ 就判亮。故端点固定，两个中间值按下表更新：

| 端点 $(a,d)$ | 新的中间值 |
|---|---|
| $(0,0)$ | $(b\wedge c,b\wedge c)$ |
| $(1,1)$ | $(b\vee c,b\vee c)$ |
| $(0,1)$ | $(b\wedge c,b\vee c)$ |
| $(1,0)$ | $(b\vee c,b\wedge c)$ |

前两行输出两个相等的值，再对它们取最小或最大都得到原值。第三行把两个值排成非降次序，再取最小在前、最大在后，不会改变它们。第四行排成非升次序，再取最大在前、最小在后，也不会改变它们。故 $n=4$ 时二值图同样只需一遍。

现在设 $1\le n\le 4$ 且 $f$ 是任意实灰度图。由命题 2.7，二值图上一遍与两遍相同，等价于对任意 $A\subseteq X$ 有 $Q(Q(A))=Q(A)$。对每个实数 $t$，两次使用该命题的阈值等式可得
$$
U_t(M(Mf))=Q(Q(U_t(f)))=Q(U_t(f))=U_t(Mf).
$$
如果两幅输出在某个像素处的值不同，以较大的那个值为阈值，就会使该像素只属于其中一个上阈值集，与上式矛盾。所以两幅输出相等。

当 $n\ge 5$ 时，将命题 2.9 的输入向右补零，即只让位置 $2,4$ 取 $1$。唯一能同时看到这两个亮点的窗口在位置 $3$，而两个端点原本都为 $0$，所以第一遍只在位置 $3$ 留下一个 $1$。第二遍所有三点窗口至多有一票亮，输出全为 $0$。二值图也是实灰度图，因而这些长度下都不幂等。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 按定义 3.2，位移 $-1$ 给落点 $x$ 提供来自 $x+1$ 的值，并加上 $1$。按定义 3.3，同一位移给起点 $x$ 提供来自 $x-1$ 的上界，并减去 $1$。对其余位移也分别按落点和起点计算，删去越界项：
$$
\begin{array}{c|l|l}
x&(\delta_b f)(x)&(\varepsilon_b f)(x)\\ \hline
0&\max(6,0+1)=6&\min(6,1+2)=3\\
1&\max(0,1+1)=2&\min(0,6-1,2+2)=0\\
2&\max(1,2+1,6-2)=4&\min(1,0-1)=-1\\
3&\max(2,0-2)=2&\min(2,1-1)=0
\end{array}
$$
因此 $\delta_b f=(6,2,4,2)$，$\varepsilon_b f=(3,0,-1,0)$。由命题 3.4，$\delta_b u\le f$ 当且仅当 $u\le\varepsilon_b f$，完整条件为
$$
u(0)\le3,\qquad u(1)\le0,\qquad u(2)\le-1,\qquad u(3)\le0.
$$

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 唯一有效的搬运是从 $0$ 到 $1$：从 $1$ 出发会落在缺失的格点 $2$，从 $3$ 出发会落到 $4$。按坐标 $0,1,3$ 的顺序，定义 3.2、3.3 给出
$$
\delta_b h=(-\infty,h(0)-2,-\infty),\qquad
\varepsilon_b h=(h(1)+2,+\infty,+\infty).
$$
按定义 3.6 复合，开运算只把腐蚀的第 $0$ 格送到第 $1$ 格，减掉刚加上的 $2$；闭运算只把膨胀的第 $1$ 格用作第 $0$ 格的上界，加回刚减去的 $2$。所以
$$
\gamma_b h=(-\infty,h(1),-\infty),\qquad
\varphi_b h=(h(0),+\infty,+\infty).
$$

若 $g$ 为实值图像，由命题 3.4 和上述腐蚀公式，可行的实值 $u$ 只需满足 $u(0)\le g(1)+2$，其余两格不受约束。这样的 $u$ 存在，例如取 $u(0)=g(1)+2$，另两格取零。对任何可行的实值 $u$，把 $u(1)$ 提高 $1$ 仍然可行，并得到严格更大的图像。因此在实值图像中没有最大元；在 $L_D$ 中最大元是 $(g(1)+2,+\infty,+\infty)$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 模板高度整体加上 $a$，不改变定义 3.2、3.3 中的索引。每个膨胀候选增加 $a$，每个腐蚀候选减少 $a$。平移保序，故非空候选集的最大值和最小值随候选一起平移；空候选集给出的端点在有限实数平移下不变。因此
$$
\delta_{b_a}h=\delta_b h+a,\qquad
\varepsilon_{b_a}h=\varepsilon_b h-a.
$$
这里图像与常数的加减按逐点理解。同理，对任意实数 $t$，把输入整体加上 $t$ 会使两种算子中的每个候选都增加 $t$，所以
$$
\delta_b(h+t)=\delta_b h+t,\qquad
\varepsilon_b(h+t)=\varepsilon_b h+t.
$$
由定义 3.6 和以上等式，
$$
\begin{aligned}
\gamma_{b_a}h
 &=\delta_b(\varepsilon_b h-a)+a=\delta_b\varepsilon_b h=\gamma_b h,\\
\varphi_{b_a}h
 &=\varepsilon_b(\delta_b h+a)-a=\varepsilon_b\delta_b h=\varphi_b h.
\end{aligned}
$$
若 $0\in S$，取 $a=-b(0)$，便有 $b_a(0)=0$，且开闭不变。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 若 $\varphi_b h=h$，可取 $v=\delta_b h$，使 $h=\varepsilon_b v$。反之，设 $h=\varepsilon_b v$。由命题 3.7，$\delta_b h=\gamma_b v\le v$。再由腐蚀保序，$\varphi_b h=\varepsilon_b\delta_b h\le\varepsilon_b v=h$。结合 $h\le\varphi_b h$，得 $\varphi_b h=h$。

命题 3.7 的幂等性和单侧性说明，$\varphi_b f$ 本身是不低于 $f$ 的闭运算不动点；若 $h\ge f$ 且 $\varphi_b h=h$，则由保序性有 $\varphi_b f\le\varphi_b h=h$，故 $\varphi_b f$ 是所求最小元。

令 $f\equiv c$ 且 $c\in\mathbb R$，记 $t_+=\max(0,t)$。第 $0$ 格的膨胀值是 $c$，其余各格为 $c+t_+$。按定义 3.3，闭运算在第 $0$ 格比较 $c$ 与 $c+t_+-t$，结果为 $c$；第 $1,2,3$ 格取 $\min(c+t_+,c+t_+-t)=c$。第 $4$ 格没有右邻上界，因此保留 $c+t_+$。故闭运算固定 $f$ 当且仅当 $t_+=0$，也就是 $t\le0$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 让两端为零，中间峰值介于两块模板的右移高度之间，取 $f=(0,2,0)$。记右移高度为 $t$，原处高度仍为 $0$。由定义 3.3，腐蚀为
$$
\bigl(\min(0,2-t),-t,0\bigr).
$$
再按定义 3.2 膨胀，第 $0$ 格只收本格的值，第 $1$ 格收本格和左邻的值，第 $2$ 格取 $\max(0,-t+t)=0$。所以开运算结果为
$$
\bigl(\min(0,2-t),\max(-t,\min(0,2-t)+t),0\bigr).
$$
代入 $t=1$ 和 $t=3$，分别得到
$$
\gamma_b f=(0,1,0),\qquad \gamma_c f=(-1,2,0).
$$
第 $0$ 格是 $\gamma_b f$ 较大，第 $1$ 格却是 $\gamma_c f$ 较大，故两图不可比。命题 3.7 的保序性比较的是**同一模板**作用于不同输入时的输出；这里输入相同，改变的是模板高度，因而不构成矛盾。

</div>
