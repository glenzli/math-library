# 习题解答

## 第一章　把作用箭头与局部坐标一起留下

<div data-mb-solution="qst-permutation-arrows-answer" data-mb-for="qst-permutation-arrows">

**解答 1.1。** 送 $1$ 到 $2$ 的置换为 $(12)$ 与 $(123)$。与 $(23)$ 复合时在左边乘 $(23)$，所以

$$
(23)(12)=(132),\qquad (23)(123)=(13).
$$

这正是两条从 $1$ 到 $3$ 的箭头。固定 $1$ 的置换可任意交换其余两点，所以 $\operatorname{Aut}(1)=\{1,(23)\}$。

</div>

<div data-mb-solution="qst-free-and-fixed-orbits-answer" data-mb-for="qst-free-and-fixed-orbits">

**解答 1.2。** 四个数字形成一个轨道，$\ast$ 单独形成一个轨道。满足 $0+a=3$ 的群元素只有 $3$，所以从 $0$ 到 $3$ 恰有这条箭头。从 $0$ 出发的每个像仍是数字，故到 $\ast$ 无箭头。每个群元素都固定 $\ast$，其自同构群为 $\mathbb Z/4\mathbb Z$。限制到四个数字后，任意两个数字 $i,j$ 之间恰有由 $j-i$ 给出的箭头。把所有数字映到同一个对象、把全部箭头映到其恒等箭头，会在每对对象的箭头集合上给出双射，也覆盖目标对象。因此所得群胚等价于离散的一点群胚。

</div>

<div data-mb-solution="qst-two-point-trivial-torsor-answer" data-mb-for="qst-two-point-trivial-torsor">

**解答 1.3。** 由命题 1.2，箭头为 $A_h(b,g)=(b,h(b)g)$，且要求 $y=h\cdot x$。在 $b_0$ 这强制 $h(b_0)=-1$，在 $b_1$ 则任意 $h(b_1)=\pm1$ 都保持坐标零。因 $B$ 离散，两种函数 $(h(b_0),h(b_1))=(-1,1),(-1,-1)$ 都连续，故恰有两条箭头。自同构时同样计算，只是 $h(b_0)$ 必为 $1$。所以自同构由 $(1,1),(1,-1)$ 给出，按点相乘构成二阶群。

</div>

<div data-mb-solution="qst-circle-pullback-answer" data-mb-for="qst-circle-pullback">

**解答 1.4。** 若 $n=2m$，$(z,z^m)$ 给全局截面。若 $n=2m+1$，则

$$
(z,w)\longmapsto (z,wz^{-m}),\qquad (z,w')\longmapsto(z,w'z^m)
$$

给 $P_n$ 与 $P_1$ 之间互逆的连续映射，因为 $(wz^{-m})^2=z^{n-2m}=z$。两式都不改变底坐标，并与 $w$ 的右乘符号相容。$P_1$ 可通过 $w\mapsto(w^2,w)$ 认作圆周上的平方覆盖，由例题 1.4 无全局截面，故 $P_n$ 也无全局截面。这一公式也适用于负整数 $n$，因为 $S^1$ 的坐标可逆。

</div>

<div data-mb-solution="qst-circle-transition-answer" data-mb-for="qst-circle-transition">

**解答 1.5。** 若有全局截面，它在两图上可写为 $s_Ua_U$、$s_Va_V$，其中 $a_U,a_V$ 取值于 $\{1,-1\}$。两张图分别连通，所以 $a_U,a_V$ 各为常数。它们在重叠上应满足 $a_U=g_{UV}a_V$，要求同一对常数在上半圆相等、在下半圆互为反号，矛盾。

在平方覆盖中，用 $s_U(e^{it_U})=e^{it_U/2}$ 与 $s_V(e^{it_V})=e^{it_V/2}$ 作两图的截面。上半圆 $t_V=t_U$，所以 $s_V=s_U$。下半圆 $t_V=t_U+2\pi$，所以 $s_V=-s_U$。两图的平凡化因而给出所指定的转移。各图映射 $(b,g)_i\mapsto s_i(b)g$ 按命题 1.3 的识别相合，得到同一个平方覆盖。

</div>

## 第二章　二次扭子怎样填满不变二次锥

<div data-mb-solution="qst-finite-field-torsor-arrows-answer" data-mb-for="qst-finite-field-torsor-arrows">

**解答 2.1。** $P_2\to P_3$ 要求 $\lambda^2=3/2=4$，在 $\mathbb F_5$ 中两解为 $\lambda=2,-2$，两条箭头的拉回分别是 $t'\mapsto 2t$ 与 $t'\mapsto -2t$。$P_1\to P_2$ 则要求 $\lambda^2=2$，而非零平方只有 $1,4$，故没有箭头。$P_2$ 到自己的等变同构满足 $\lambda^2=1$，给 $t\mapsto t$ 和 $t\mapsto-t$。一个 $k$ 标架会给出 $t^2=2$ 的一个 $k$ 根，同样因 $2$ 非平方而不存在。

</div>

<div data-mb-solution="qst-rescale-object-answer" data-mb-for="qst-rescale-object">

**解答 2.2。** 三个对象的 $(ab^2,abc,ac^2)$ 都是 $(18,-6,2)$。记它们依题设次序为 $A,B,C$。从 $A$ 到 $B$，第一条坐标等式 $3=\lambda\cdot1$ 强制 $\lambda=3$，它也满足 $18=3^2\cdot2$ 和 $-1=3(-1/3)$。从 $A$ 到 $C$，$3=\lambda(-1)$ 强制 $\lambda=-3$，另两个等式也满足。从 $B$ 到 $C$，$1=\lambda(-1)$ 强制 $\lambda=-1$，它确实保持 $18$ 并把 $1/3$ 拉回到 $-1/3$。反向箭头的标量也是 $-1$。三条箭头均唯一，每次都有非零坐标迫使指定的比例。

</div>

<div data-mb-solution="qst-invariant-degree-four-answer" data-mb-for="qst-invariant-degree-four">

**解答 2.3。** 同时反号在总次数四上乘 $(-1)^4=1$，所以所有四次齐次多项式都不变。一组基是 $x^4,x^3y,x^2y^2,xy^3,y^4$，依次可写成 $u^2,uv,uw,vw,w^2$。此外 $v^2$ 也代入到 $x^2y^2$，与 $uw$ 同像。其余四个像以及 $x^2y^2$ 都是互异单项式，所以任意线性关系必须使这四个像的系数分别为零，以及 $uw,v^2$ 的系数相加为零。关系空间恰由 $uw-v^2$ 张成。

</div>

<div data-mb-solution="qst-real-negative-axis-answer" data-mb-for="qst-real-negative-axis">

**解答 2.4。** 此时 $w\ne0$，标准代表为 $(-9,0,1)$。另一个代表 $(-1,0,3)$ 有同样的不变坐标。从后者到前者必须取 $\lambda=3$，因为 $3=\lambda\cdot1$，且 $-9=3^2(-1)$。反方向的标量为 $1/3$。两个对象都有非零的 $y$ 坐标系数，因此各自的自同构只有恒等。普通实数坐标将要求 $y^2=-9$，无解。在 $\mathbb C$ 上，选标准代表的标架 $t=3i$，得到普通坐标 $(0,3i)$，其反号点也给同一对象。

</div>

<div data-mb-solution="qst-count-rational-objects-answer" data-mb-for="qst-count-rational-objects">

**解答 2.5。** $u\ne0$ 时，$u$ 有 $4$ 种取法，$v$ 任取 $5$ 个域元素，$w=v^2/u$ 随之确定，共 $20$ 点。$u=0$ 时必 $v=0$，$w$ 可取 $5$ 个值。因此 $Q(k)$ 有 $25$ 点，其中 $24$ 点非零。每个非零点给唯一对象同构类，原点给两个平方类，因为 $\mathbb F_5^\times$ 的平方子群有两个元素。商栈共 $24+2=26$ 个对象同构类。

通常的反号在 $k^2$ 的 $24$ 个非零向量上自由，得 $12$ 个非零轨道，再加原点，共 $13$ 个。由定理 2.3，每个有普通坐标的非零锥点只对应一个这样的轨道。因而在非零锥点上有 $24-12=12$ 个同构类需要非平凡扭子。在原点，通常轨道只给平凡扭子的对象，还有一个非平凡扭子的对象。总差额为 $12+1=13$。

</div>
