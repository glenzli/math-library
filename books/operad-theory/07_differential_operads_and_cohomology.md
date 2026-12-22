# 第七章　微分 Operad 与上同调运算

上链复形上仍可作多线性运算，但一个运算即使能输入若干循环，也未必输出循环。要让它传到上同调，还必须保证把一个输入改成同上同调类的代表时，输出只相差一个边界。下面先给端同态本身加上微分，再用一条带符号的 Leibniz 规则说明什么时候可以传递。最后在域上证明：对端同态 Operad 而言，这一过程不会遗漏上同调空间中的任何多线性运算。

## 7.1 给输入张量加微分

本章用上链约定：复形 $V$ 有次数 $+1$ 的微分 $d_V$ 且 $d_V^2=0$。对齐次输入定义
$$
D_n(v_1\otimes\cdots\otimes v_n)
=\sum_{i=1}^n (-1)^{\sum_{a<i}|v_a|}
v_1\otimes\cdots\otimes d_Vv_i\otimes\cdots\otimes v_n .
\tag{7.1}
$$
$n=0$ 时取 $D_0=0$。单次作用正是把次数 $1$ 的 $d_V$ 放在第 $i$ 个因子，其符号来自式 (6.1)。再作用一次时，若两次选择同一个位置，因 $d_V^2=0$ 而消失；若选择 $i<j$，先动 $i$ 会把 $j$ 左边的总次数增加 $1$，而先动 $j$ 不影响 $i$ 的前缀，所以同一输出的两个次序符号相反。故 $D_n^2=0$。

分次换位与张量微分交换。对相邻两因子 $U,W$，微分为 $d_U\otimes\mathrm{id}+\mathrm{id}\otimes d_W$，式 (6.2) 说明换位分别把这两项送到 $\mathrm{id}\otimes d_U$ 与 $d_W\otimes\mathrm{id}$ 再换位；因另一个因子的恒等映射次数为零，这里不再多变号。其余因子取恒等，结论对任意相邻换位成立，因而对任何 $T_\sigma$ 成立。

## 7.2 给多线性映射加微分

一般地，对上链复形 $U,W$ 之间次数为 $p$ 的映射 $f$，定义
$$
\partial f=d_W f-(-1)^p f d_U .
\tag{7.2}
$$
这里 $\operatorname{Hom}(U,W)$ 在第 $p$ 次记录全部次数 $p$ 的线性映射，无须先要求它们与微分相容。式 (7.2) 将次数增加 $1$；再次作用时，两项平方为零，包含 $d_W f d_U$ 的两项系数为 $-(-1)^p$ 与 $-(-1)^{p+1}$，相消。因此它定义了一个复形。次数零的循环正是上链映射；次数零的边界是形如 $d_W s+s d_U$ 的映射，其中 $|s|=-1$，这也是通常的链同伦差。

**引理 7.1（复合与张量的 Leibniz 规则）。** 对可复合的齐次映射 $F,G$，以及可取张量的齐次映射 $f,g$，
$$
\begin{aligned}
\partial(FG)&=(\partial F)G+(-1)^{|F|}F(\partial G),\\
\partial(f\otimes g)&=(\partial f)\otimes g+(-1)^{|f|}f\otimes(\partial g).
\end{aligned}
\tag{7.3}
$$

**证明。** 第一式代入式 (7.2)，含中间复形微分的两项相消，剩下目标微分与源微分。第二式设 $f:U\to U'$、$g:W\to W'$，分别写张量微分 $D=d_U\otimes\mathrm{id}+\mathrm{id}\otimes d_W$、$D'=d_{U'}\otimes\mathrm{id}+\mathrm{id}\otimes d_{W'}$。令 $p=|f|,q=|g|$，则式 (6.2) 给出
$$
D'(f\otimes g)=d_{U'}f\otimes g+(-1)^p f\otimes d_{W'}g,\qquad
(f\otimes g)D=(-1)^q f d_U\otimes g+f\otimes g d_W.
$$
作差 $D'(f\otimes g)-(-1)^{p+q}(f\otimes g)D$，把含 $d_U,d_{U'}$ 的项合并，再合并另一组，正是右式。

**定理 7.2（微分端同态 Operad）。** 给第六章的 $\operatorname{End}(V)(n)=\operatorname{Hom}(V^{\otimes n},V)$ 用式 (7.2) 的微分，以 $D_n$ 为源微分。单位被微分消去、换标与微分交换，且
$$
\partial(f\circ_i g)=(\partial f)\circ_i g+(-1)^{|f|}f\circ_i(\partial g).
\tag{7.4}
$$

**证明。** 恒等映射显然是次数零的循环，换标在运算上是前置链映射 $T_{\sigma^{-1}}$，由式 (7.3) 第一条知微分与换标交换。将插入写成 $f G_i$，其中 $G_i$ 是除了在第 $i$ 块取 $g$ 之外均取恒等的张量映射。用式 (7.3) 第二条，只有第 $i$ 块微分留下，且前面的恒等映射次数为零，所以 $\partial G_i$ 恰是把该处替换为 $\partial g$ 所得的张量映射。再用第一条复合规则得到式 (7.4)。

一般的**微分分次 Operad**（简称 dg Operad）是逐元数带这种次数 $+1$ 微分的分次 Operad，要求单位、换标与插入满足定理 7.2 所列的三项条件。态射取保次数、保 Operad 运算且交换微分的线性映射族。给复形 $V$ 一个 $P$-代数结构，就是给出 dg 态射 $P\to\operatorname{End}(V)$。例如把第四章的对称结合 Operad 放在零次、微分取零，二元生成元的像是零次结合乘法 $\mu$。条件 $\partial\mu=0$ 按式 (7.1) 展开就是
$$
d_V(\mu(v,w))=\mu(d_Vv,w)+(-1)^{|v|}\mu(v,d_Vw).
$$
反过来，满足该式的结合乘法在零次循环构成的普通对称 Operad 中给出第四章所述的求值态射，因源的微分为零，它也是 dg 态射。故所得正是无指定乘法单位的微分分次结合代数；结合关系与微分相容性是两个不同的要求。

## 7.3 哪些运算可以传给上同调

记 $H(P)(n)=\ker\partial/\operatorname{im}\partial$，逐次取商。根据式 (7.4)，两个循环的插入仍是循环；若其中一个改动一个边界，插入的差也是边界。例如 $\partial a\circ_i g=\partial(a\circ_i g)$ 当 $\partial g=0$；若改动的是第二项，用 $f\circ_i\partial b=(-1)^{|f|}\partial(f\circ_i b)$。故插入降到 $H(P)$，换标和单位也降到商上，原来的等式继续成立。给定 $P\to\operatorname{End}(V)$，便得到 $H(P)\to H(\operatorname{End}(V))$。

对端同态还可以直接在循环输入上求值。若 $\partial f=0$ 且输入都是循环，式 (7.2) 表明输出也是循环。若将第 $i$ 个输入改动一个边界 $d_V w$，相应的输入张量之差是把该槽换成 $w$ 后再取 $D_n$ 的结果乘以前缀符号；而 $fD_n=(-1)^{|f|}d_V f$，所以输出的改动为边界。若 $f$ 自身是 $\partial b$，在循环张量上其值为 $d_V b$ 的值，仍是边界。于是有自然的分次 Operad 态射
$$
H(\operatorname{End}(V))\longrightarrow\operatorname{End}(H(V)).
\tag{7.5}
$$
各输入的次数在取类时不变，故式 (6.3) 的符号完全相同，验证了保插入；换标及单位也可直接用代表检验。

## 7.4 在域上不会漏掉运算

**定理 7.3（域上的上同调端同态）。** 若底环是域，则式 (7.5) 在每个元数和次数上都是同构。

**证明。** 先说明一个线性拆分。对任一复形 $U$，在每次的循环空间中选一份代表上同调的补空间，再为循环空间选一份在整个次空间内的补空间。该后补空间由 $d_U$ 同构映到下一次的边界空间，所以可以定义次数 $-1$ 的映射 $s_U$：在边界上取此同构的逆，在选出的上同调代表及后补空间上取零。令 $i_U:H(U)\to U$ 选所取代表，$p_U:U\to H(U)$ 投到上同调分量，二者均为链映射，且
$$
p_U i_U=\mathrm{id},\qquad
\partial s_U=d_U s_U+s_Ud_U=\mathrm{id}_U-i_U p_U .
\tag{7.6}
$$
后一等式在三类直和分量上逐项成立：对代表为零，对边界由 $d_U s_U$ 取恒等，对后补空间由 $s_Ud_U$ 取恒等。

由此先比较任意两复形 $U,W$ 的映射。上同调间的次数 $p$ 映射 $\varphi$ 有循环代表 $i_W\varphi p_U$。任意同次循环 $f:U\to W$ 与这个代表（取 $\varphi=p_W f i_U$）的差是边界。写 $A_U=i_U p_U$、$A_W=i_W p_W$，分解为
$$
f-A_W f A_U=(\mathrm{id}-A_W)f+A_W f(\mathrm{id}-A_U)
=\partial(s_W f)+(-1)^p\partial(A_W f s_U).
$$
最后一步用式 (7.3)、(7.6) 与 $\partial f=0$。这给出 $H(\operatorname{Hom}(U,W))\cong\operatorname{Hom}(H(U),H(W))$。

最后给 $U=V^{\otimes n}$ 确认上同调张量。令 $A=i_Vp_V$，从 $H(V)^{\otimes n}$ 到 $V^{\otimes n}$ 用 $i_V^{\otimes n}$，反向用 $p_V^{\otimes n}$。一个复合显然是恒等；另一个复合 $A^{\otimes n}$ 与恒等之差为边界，因为
$$
S=\sum_{j=1}^n A^{\otimes(j-1)}\otimes s_V\otimes\mathrm{id}^{\otimes(n-j)}
\quad\text{满足}\quad
\partial S=\mathrm{id}^{\otimes n}-A^{\otimes n}.
$$
这里对每项使用张量 Leibniz 规则，仅中间的 $s_V$ 有非零微分，替换为 $\mathrm{id}-A$ 后各项相消。$n=0$ 时两边本来都是零次的 $k$。因此 $H(V)^{\otimes n}\to H(V^{\otimes n})$ 是取循环张量的同构。把前面的映射比较用在 $U=V^{\otimes n},W=V$，得到的正是式 (7.5)，故其逐元数同构。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 令 $V$ 仅含 $|u|=0,|v|=1$ 的两个基向量，且 $d(u)=v,d(v)=0$。写出一元端同态的四个单基向量映射及其微分，证明一元端同态复形的上同调为零。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 对同一个两项复形，写出 $V\otimes V$ 的全体基张量及其微分，直接求其上同调。核对两种使 $u\otimes u$ 变成 $v\otimes v$ 的次序符号。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 在 $k[x]\oplus k[x]\eta$ 中取 $|x|=0,|\eta|=1,\eta^2=0$，令 $d(f)=f'(x)\eta$，且 $d(g\eta)=0$。验证它是微分分次结合代数，并分别求特征零和特征 $p>0$ 时的 $H^0,H^1$。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $f,g$ 是某个 dg Operad 中的齐次循环。若将第二项 $g$ 换成同次的 $g+\partial b$，给出一个明确的元素使两份插入结果之差恰是它的微分。若改的是第一项 $f$，相应的符号有何不同？

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 设复形 $V$ 上存在次数 $-1$ 的 $s$ 满足 $d s+s d=\mathrm{id}_V$。不用定理 7.3，直接为每个元数的 $\operatorname{End}(V)$ 写出一个收缩同伦，并解释为何零元情形也在证明之内。

</div>
