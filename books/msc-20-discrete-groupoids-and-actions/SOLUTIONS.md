# 习题解答

## 第一章

<div data-mb-solution="answer-gpd-01-finite-relation" data-mb-for="gpd-01-finite-relation">

**1.1。** 每个等价类给出一个分支，分别有 $3,2,1$ 个对象。每个对象只有自己的一条恒等箭头作为自同构，因此对象群都平凡。每个含 $n$ 个对象的类有 $n^2$ 条箭头，因为源和靶可独立任选，而一旦选定便只有一条箭头。总数是 $3^2+2^2+1^2=14$，这里已包括所有恒等箭头。

</div>

<div data-mb-solution="answer-gpd-01-cyclic-orbits" data-mb-for="gpd-01-cyclic-orbits">

**1.2。** 两条轨道分别为 $\{*\}$ 和 $\{0,1\}$。对象 $*$ 的稳定子是 $C_4$，对象 $0,1$ 的稳定子都是模 $2$ 约化映射的核 $\{0,2\}$。从 $0$ 到 $1$ 的箭头由奇数剩余类给出，即 $(1,0),(3,0)$。全部箭头是 $(g,x)$（$g\in C_4,x\in X$），每个源对象有四条，故总数为 $4\cdot3=12$。

</div>

<div data-mb-solution="answer-gpd-01-two-arrows" data-mb-for="gpd-01-two-arrows">

**1.3。** 对象 $1$ 的稳定子恰为 $\{e,(23)\}$。已知 $(12)$ 送 $1$ 到 $2$，命题 1.2 给出所有群标签为 $(12)e$ 和 $(12)(23)$。后一个置换是 $(123)$，因为它依次把 $1,2,3$ 送到 $2,3,1$。所以箭头是 $((12),1)$ 和 $((123),1)$。

</div>

<div data-mb-solution="answer-gpd-01-change-conjugation" data-mb-for="gpd-01-change-conjugation">

**1.4。** $h=ba^{-1}$ 是 $y\to y$ 的箭头。由 $ha=b$ 得 $b^{-1}=a^{-1}h^{-1}$，所以对任意 $g\in H_x$，

$$
bgb^{-1}=h(aga^{-1})h^{-1}.
$$

右边的括号内元素在 $H_y$ 中，因此右边正是在先用 $a$ 共轭以后，再用 $h$ 对目标群作内共轭。

</div>

<div data-mb-solution="answer-gpd-01-translation-and-conjugation" data-mb-for="gpd-01-translation-and-conjugation">

**1.5。** 左平移中 $g x=y$ 的唯一解为 $g=yx^{-1}$，故从 $x$ 到 $y$ 恰一条箭头。将 $(g,x)$ 送到 $(gx,x)$ 给出到 $\mathcal P(G)$ 的同构，因为复合时只需保留起点与终点。若 $G$ 阿贝尔，共轭作用固定每个元素，因此分支分别只有一个对象 $x$。每个这样的分支仍有全部 $g\in G$ 标记的自同构，所以共轭作用群胚是按 $x\in G$ 索引的 $\mathbf B G$ 的不交并。

</div>

## 第二章

<div data-mb-solution="answer-gpd-02-conjugation-skeleton" data-mb-for="gpd-02-conjugation-skeleton">

**2.1。** 可取 $e,(12),(123)$ 为三个代表对象。其对象群分别为 $S_3,\langle(12)\rangle,\langle(123)\rangle$，所以骨架同构于 $\mathbf B S_3\sqcup\mathbf B C_2\sqcup\mathbf B C_3$。

$(123)$ 共轭把 $(12)$ 送到 $(23)$，故可作所给的运输箭头。$(13)$ 同样把 $(12)$ 送到 $(23)$。因此 $r_u$ 所用的群乘积为 $(123)^{-1}(13)$。先作 $(13)$ 再作 $(132)$，计算得 $(12)$，这正是代表对象 $(12)$ 的稳定子中的非平凡元。

</div>

<div data-mb-solution="answer-gpd-02-equivalent-not-isomorphic" data-mb-for="gpd-02-equivalent-not-isomorphic">

**2.2。** $\mathcal P(\{x,y\})$ 各对象之间都有唯一箭头，所以积群胚只有一个分支。每个对象上的自同构就是第一因子的 $C_2$。选 $x$ 作代表，骨架为 $\mathbf B C_2$，由定理 2.2 得等价。若存在群胚同构，对象之间必有双射，但两者分别有一个和两个对象，故不同构。

</div>

<div data-mb-solution="answer-gpd-02-explicit-transport-change" data-mb-for="gpd-02-explicit-transport-change">

**2.3。** 在积群胚中复合的群坐标相加，箭头反向时群坐标取负。故

$$
r_u(a)=0+k+0=k,\qquad r_{u'}(a)=-1+k+0=k-1 .
$$

两个重建作用的自然同构在 $x$ 处是恒等，在 $y$ 处是平移 $s\mapsto s-1$，因为比较用的 $k_y=-1$、$k_x=0$。沿 $a$ 先用旧作用再取 $y$ 处分量得到 $s+k-1$，先取 $x$ 处分量再用新作用也得到 $s+k-1$，自然性成立。

</div>

<div data-mb-solution="answer-gpd-02-pair-groupoid-actions" data-mb-for="gpd-02-pair-groupoid-actions">

**2.4。** 对集合值作用 $S$，取常值集合 $A=S_b$，其每条箭头均作恒等。用唯一箭头 $u_x=(x,b)$，令自然同构的分量为 $S(u_x):A\to S_x$。这些是双射。若 $a=(y,x)$，则 $a u_x=u_y$，因此 $S(a)S(u_x)=S(u_y)$，给出所求的自然性。

若两个常值作用的集合为 $A,B$，其间的自然变换由函数 $f_x:A\to B$ 构成。因为每条箭头在两个作用中都作恒等，而任意 $x,y$ 间都有箭头，要求自然恰为 $f_y=f_x$。所以任意一个函数 $A\to B$ 都且只给出一个自然变换。

</div>

<div data-mb-solution="answer-gpd-02-regular-action-automorphisms" data-mb-for="gpd-02-regular-action-automorphisms">

**2.5。** 由定理 2.3，限制到代表对象给出自然变换与等变映射的双向对应。对于这里重建的特定作用，也可以直接看出这一点。每条运输箭头 $u_x$ 在重建作用下都给出恒等变换，因为 $r_u(u_x)=1$。因此自然性要求各对象的分量都等于代表对象处的分量，而代表对象处的分量恰需与左 $H$ 作用交换。

任一等变映射 $\phi:H\to H$ 满足 $\phi(h)=h\phi(e)$，所以它是右乘 $r_a$，其中 $a=\phi(e)$。任一这样的右乘确实等变且可逆。对任意 $h$，

$$
(r_a\circ r_b)(h)=(hb)a=h(ba)=r_{ba}(h).
$$

因此从反群 $H^{\mathrm{op}}$ 到自然自同构群的 $a\mapsto r_a$ 为群同构。反群使用同一元素集合而将乘法顺序反转。

</div>
