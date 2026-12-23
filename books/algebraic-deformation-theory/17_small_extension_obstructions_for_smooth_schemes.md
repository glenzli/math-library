# 第十七章　从三重交集读出提升障碍

设各张仿射图保持平凡，原有过渡也都能逐张抬升。仍要逐个检查三重交集上的乘法关系：同一个截面经过两条换坐标路径，抬升后的值可能不同。对小扩张，这个差是一个普通导子；它的上同调类准确说明能否修补。这个判据把两个问题分开：只是把某条过渡换一个提升，还是必须改变原来在较薄底环上的形变。章末再用射影直线和上章的双覆盖，比较可提升与提升唯一这两件事。

## 17.1　一个小扩张的哪些修正可交换

沿用第十六章的 $X,\mathcal U,\mathcal T_X$。设 $R'\twoheadrightarrow R$ 是局部 Artin $k$-代数的小扩张，$I=\ker(R'\to R)$，$\mathfrak m_{R'}I=0$，因此 $I^2=0$，且 $I$ 是有限维 $k$-向量空间。取 $X$ 的任一仿射开集，坐标环记为 $A$。令 $G_{R'}(A)$ 为 $A\otimes_k R'$ 上模 $\mathfrak m_{R'}$ 为恒等的 $R'$-代数自同构群。$G_R(A)$ 同样定义。

**引理 17.1（中心核）。** 还原映射 $G_{R'}(A)\to G_R(A)$ 满射。其核由
$$
h(d):f\longmapsto f+d(\bar f),
\qquad
d\in\operatorname{Der}_k(A,A)\otimes_k I
$$
给出，其中 $\bar f$ 是 $f$ 的特殊纤维像，$d$ 视为取值于 $A\otimes_k I$ 的导子。$h$ 把加法变为复合，且其像位于 $G_{R'}(A)$ 的中心。

**证明。** 先取旧自同构在 $A$ 上的限制，再通过形式光滑性沿 $A\otimes_k R'\to A\otimes_k R$ 抬升，$R'$-线性延拓得代数自映射 $g$。由于模 $\mathfrak m_{R'}$ 为恒等，$R'$-线性映射 $N=g-\mathrm{id}$ 将每一极大理想幂滤过层送进下一层，故 $N$ 幂零，$\mathrm{id}+N$ 有有限几何级数给出的线性逆。双射的代数映射的逆亦保持乘法。因此 $g$ 是所需的提升。

若 $\sigma$ 在 $R$ 上为恒等，则 $\sigma-\mathrm{id}$ 值在 $A\otimes_k I$ 中，且由 $R'$-线性与 $\mathfrak m_{R'}I=0$ 知它在 $\mathfrak m_{R'}(A\otimes_k R')$ 上为零，故经 $\bar f$ 因子化。展开乘法并使用 $I^2=0$，得到导子恒等式。选 $I$ 的有限 $k$-基可逐分量确认 $\operatorname{Der}_k(A,A\otimes_k I)=\operatorname{Der}_k(A,A)\otimes_k I$。反之每个这样的导子都给出 $h(d)$，逆为 $h(-d)$，两个修正的复合是相加。最后任何 $g\in G_{R'}(A)$ 在 $A\otimes_k I$ 上为恒等，因为它在 $A$ 上的偏差乘 $I$ 为零；同时 $\overline{g(f)}=\bar f$。这两条使 $gh(d)(f)=h(d)g(f)$。$\square$

## 17.2　障碍为何是一个二阶余循环

给定带标记的 $R$-形变 $X_R$，选平凡坐标及过渡 $g_{ij}$。我们所说的一个提升，是平坦的 $R'$-形变 $X_{R'}$ **连同**一个带标记同构 $X_{R'}\times_{\operatorname{Spec}R'}\operatorname{Spec}R\simeq X_R$；比较提升时必须保持这个指定同构。命题 16.1 的相对版本表明：若这样的提升已经存在，它的每张局部坐标都可选为给定旧坐标的提升。以下会直接构造这些兼容坐标，不先假设有整体提升。

对每个 $i<j$ 任选引理 17.1 给出的过渡提升 $\widetilde g_{ij}$，反向取逆，$i=j$ 取恒等。三重交 $U_{ij\ell}$ 上定义 $c_{ij\ell}$：
$$
\widetilde g_{ij}\widetilde g_{j\ell}
  =h(c_{ij\ell})\,\widetilde g_{i\ell},\qquad
c_{ij\ell}\in\Gamma(U_{ij\ell},\mathcal T_X)\otimes_k I .
\tag{17.1}
$$
因为旧过渡已满足乘法关系，左右相除确在中心核内。各重交上的限制记号仍省略。

**定理 17.2（障碍、提升和相对自同构）。** 上式确定一个与选取无关的障碍
$$
o(X_R,R')=[c]\in H^2(X,\mathcal T_X\otimes_k I).
$$
存在提升当且仅当 $o(X_R,R')=0$。若存在，提升的同构类受到 $H^1(X,\mathcal T_X\otimes_k I)$ 的自由传递作用，即是它的一个挠集；任一提升在 $R$ 上还原为恒等的自同构群，是 $H^0(X,\mathcal T_X\otimes_k I)$ 的加法群。

**证明。** 在四重交 $U_{ij\ell r}$ 上按两种括号计算 $\widetilde g_{ij}\widetilde g_{j\ell}\widetilde g_{\ell r}$。第一种产生修正 $c_{ij\ell}+c_{i\ell r}$，第二种产生 $c_{j\ell r}+c_{ijr}$。这里可以把中间冒出的修正移到最左边，正是用到了引理的中心性。因此
$$
(\delta c)_{ij\ell r}=c_{j\ell r}-c_{i\ell r}+c_{ijr}-c_{ij\ell}=0.
$$
若另一组提升写成 $\widetilde g'_{ij}=h(b_{ij})\widetilde g_{ij}$，由 (17.1) 得
$$
c'_{ij\ell}=c_{ij\ell}+b_{ij}+b_{j\ell}-b_{i\ell}=(c+\delta b)_{ij\ell}.
$$
故选提升不影响 $[c]$。若旧坐标由 $a_i$ 改过，则先抬升各 $a_i$，用 $\widetilde a_i\widetilde g_{ij}\widetilde a_j^{-1}$ 作新的过渡提升，核的中心性又使 $c$ 不变。换覆盖也不变：将两组数据限制到由交集组成的公共仿射细化，二者在每一张图上只差旧坐标的变化。具体地，把 (17.1) 用于任意顺序的三个指标时，交换前两个或后两个指标都会把 $c$ 变成 $-c$，这是将 (17.1) 左乘或右乘一个反向过渡、然后用中心性所得；重复指标时 $c=0$。因此细化得到的就是通常交错 Čech 限制，仿射覆盖与拟凝聚层的比较上同调将它们识别为同一个类。

如果 $[c]=0$，选 $b$ 使 $\delta b=-c$，校正后所有三重交过渡精确相合，于是按第十六章拼出提升。若已经有提升，可沿用给定旧坐标选它的局部坐标，此时三重交误差为零，故原来的障碍亦为零。

一旦固定一组确实满足关系的过渡提升，其余这样的提升相差 $h(b_{ij})$，充要条件是 $\delta b=0$。保持指定还原同构的局部换坐标都形如 $h(v_i)$，把 $b_{ij}$ 再改为 $b_{ij}+v_i-v_j$。所以同构类的差由 $H^1$ 给出，且每个差都有恰一个类。选初始提升只是给集合选一个原点。对一个固定的提升，保持过渡等价于 $v_i=v_j$ 在交集上相等，故相对自同构来自全局导子。$I$ 有限维，选择基即把带 $I$ 的 Čech 复形识别为相应多份的直和；以上群可等价写为 $H^q(X,\mathcal T_X)\otimes_k I$。$\square$

## 17.3　两张图上的提升，与大于一层的核

若 $X$ 由两张仿射图覆盖，交错 Čech 复形没有二阶项。因此射影直线和第十六章的 $E$ 上，任何给定形变均可沿小扩张提升。对射影直线，$H^1=0$ 还说明相对提升的同构类唯一，但相对自同构仍为 $I^{\oplus3}$；对 $E$，同构类之间的差是一份 $I$，相对自同构也有一份 $I$。这区分了“有几个同构类”和“一个对象有几个对齐它自身的办法”。

更一般地，只要 $H^2(X,\mathcal T_X)=0$，任意满射 $R'\twoheadrightarrow R$ 都可按第十二章用极大理想幂分解成一串小扩张，并逐次提升。这是存在性判据：若 $H^2$ 不为零，不能只凭它非零就断言某个具体形变有障碍，仍要计算 $[c]$。

小扩张的 $\mathfrak m_{R'}I=0$ 不能直接降为 $I^2=0$。例如 $R'=k[t]/(t^4)\to R=k[t]/(t^2)$ 的核 $I=(t^2)$ 平方为零，但 $t^3\ne0$。在 $R'[x]$ 上取 $g(x)=x+t$、$h(x)=(1+t^2)x$。两者都还原为特殊纤维的恒等，$h$ 还在 $R$ 上为恒等，然而
$$
g(h(x))-h(g(x))=(1+t^2)(x+t)-((1+t^2)x+t)=t^3.
$$
所以这次较大的核并非中心核。逐步分解成小扩张，是为了保证每一步都可用上面的加法 Čech 计算。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 在 $k[x,x^{-1}]\otimes_k k[\varepsilon]/(\varepsilon^3)$ 上，给定 $p,r\in k[x,x^{-1}]$。验证 $x\mapsto x+\varepsilon p(x)+\varepsilon^2r(x)$ 定义一个自同构，求出逆在 $x$ 上的公式，并说明何以任一旧过渡 $x\mapsto x+\varepsilon p(x)$ 的提升都这样写。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在 $\mathbb A^1_{\mathbb Q}$ 上取 $U_0=D(x)$、$U_1=D(x-1)$、$U_2=D((x-2)(x-3))$，其中 $D(f)$ 表示 $f$ 可逆的基本开。令 $R=\mathbb Q$、$R'=\mathbb Q[\varepsilon]/(\varepsilon^2)$。三对交集上分别取 $\widetilde g_{01},\widetilde g_{12},\widetilde g_{02}$ 为给 $x$ 加上 $2\varepsilon,3\varepsilon,\varepsilon$ 的映射。算出三重交误差、用一个修正消去它，并给出将修正后过渡都变成恒等的一组局部坐标。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 设 $\operatorname{char}k\ne2$，令 $V=(x^{-1}y)D$ 是第十六章 $E$ 两张图交集上的导子。直接构造以 $\mathrm{id}+\varepsilon V$ 作旧过渡的一阶形变在 $k[\varepsilon]/(\varepsilon^3)$ 上的一个提升，再用 $V$ 给出其余相对提升的所有同构类。说明为什么不同系数不能由保持旧坐标的同构认同。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在本章非小扩张的例子里，改用 $g_u(x)=x+ut$ 与 $h_v(x)=(1+vt^2)x$，$u,v\in k$。计算群交换子 $g_uh_vg_u^{-1}h_v^{-1}$，并说明哪一步小扩张含有这个差。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 设 $R=k[s,t]/(s,t)^4$。证明任意带标记的 $\mathbf P^1_k$ 的 $R$-形变均与平凡形变带标记同构；证明时须能逐层保持已选好的还原同构。求平凡 $R$-形变中还原到 $R/(s,t)^3$ 为恒等的自同构群。

</div>
