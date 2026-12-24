# 第五十二章　有限环面覆盖与正规化：同一个扇面上的不同整数格

上一章的格满射可以产生正维纤维；若两个格有相同秩而映射的余核有限，则环面之间只剩有限纤维。但边界上的延拓仍可能把一整条例外曲线压缩成一点。要刻画有限态射，必须同时检查格指数和扇面的对应。本章从单项式环的整性出发，证明同秩有限环面态射的扇面判据，辨认其正规化性质，再计算有限覆盖的环面核。

## 52.1 有限指数子格上的仿射坐标环

令 $M'\subseteq M$ 为有限指数的自由阿贝尔群，写 $d=[M:M']$。通过对偶格的实化同一化，可把两者看成同一个实向量空间中的格。取任意有理强凸锥 $\sigma$ 于共同的对偶实向量空间中，记
$$
 A=k[\sigma^\vee\cap M'],\qquad
 B=k[\sigma^\vee\cap M].
$$
我们首先证明 $B$ 是有限 $A$-模。因为对任意 $m\in M$，商群 $M/M'$ 的阶为 $d$，故 $dm\in M'$。当 $m\in\sigma^\vee$，还得到 $dm\in\sigma^\vee\cap M'$。于是字符 $\chi^m$ 满足首一方程
$$
 Z^d-\chi^{dm}=0
 \tag{52.1}
$$
于 $A[Z]$ 中。由 Gordan 引理（第三十八章），$\sigma^\vee\cap M$ 是有限生成单子，即使对偶锥含直线也如此。取有限生成元 $m_1,\ldots,m_s$，则 $B$ 作为 $A$-代数由 $\chi^{m_1},\ldots,\chi^{m_s}$ 生成。每个生成元的幂次可由 (52.1) 降到 $0,\ldots,d-1$，所以有限多个乘积
$$
 \chi^{e_1m_1+\cdots+e_sm_s},
 \qquad 0\le e_i<d,
$$
张成 $B$ 作为 $A$-模。因此包含映射 $A\hookrightarrow B$ 定义有限仿射态射。这一步不需要基域含单位根，也不需要其特征与 $d$ 互素。

该结论只给出有限性，尚未保证这些乘积线性无关。只有在整个环面上我们才有一个天然的秩 $d$ 自由模描述。

## 52.2 稠密环面上的次数与函数域

令 $C=k[M']$、$D=k[M]$。选 $M/M'$ 的一组代表元 $m_1,\ldots,m_d$。每个 $m\in M$ 唯一写成 $m_i+m'$，其中 $m'\in M'$，所以
$$
 k[M]=\bigoplus_{i=1}^d k[M']\,\chi^{m_i}.
 \tag{52.2}
$$
线性无关性直接来自不同陪集的单项式支撑互不相交。因此环面态射有限且平坦，次数为 $d$。

对任一有理强凸锥，$\sigma^\vee$ 在 $M_\mathbb R$ 中满维；取内部格点 $u$，则对于任意 $m\in M$，当 $r$ 足够大时 $ru,ru+m$ 都在 $\sigma^\vee\cap M$ 中。因而每个字符可写为该单子环中两个字符之商。对 $M'$ 同样成立，所以
$$
 \operatorname{Frac}(A)=\operatorname{Frac}(C),\qquad
 \operatorname{Frac}(B)=\operatorname{Frac}(D).
$$
用 $\operatorname{Frac}(C)$ 对 (52.2) 局部化，得到一个 $d$ 维的代数且仍是整环。有限维域上整代数必为域：非零元素的乘法线性映射单射，因有限维而满射，故有逆元。这一局部化于是等于 $\operatorname{Frac}(D)$，证明
$$
 [\operatorname{Frac}(B):\operatorname{Frac}(A)]=d.
 \tag{52.3}
$$
若基域特征整除 $d$，这里仍是完整的域次数，不应理解为可分次数。

## 52.3 正规化于有限函数域扩张

设 $L=\operatorname{Frac}(B)$。根据第三十八章的饱和单子正规性，$\sigma^\vee\cap M$ 的单子环 $B$ 在 $L$ 中整闭。具体说，若 $\ell m\in\sigma^\vee\cap M$、$m\in M$ 且 $\ell$ 为正整数，则锥的齐次性给 $m\in\sigma^\vee$，因此该单子是饱和的；上节已经说明其生成的群是整个 $M$。

令 $\widetilde A$ 为 $A$ 在 $L$ 内的整闭包。52.1 说明 $B\subseteq\widetilde A$。反过来任意 $z\in\widetilde A$ 满足系数在 $A$ 中的首一方程，而 $A\subseteq B$，故 $z$ 也整于 $B$。由 $B$ 整闭得 $z\in B$。因此
$$
 \boxed{\widetilde A=k[\sigma^\vee\cap M].}
 \tag{52.4}
$$
这就是有限覆盖对应的正规化公式。它特别适用于扇面里非光滑的仿射图，不要求每个锥由格基生成。

## 52.4 一个扇面判据：为何细分一般不有限

设现在 $\varphi:N\hookrightarrow N'$ 为有限指数格嵌入，$\Sigma,\Delta$ 为格 $N,N'$ 上的扇面。记 $M',M$ 为各自对偶格，则 $\varphi^*:M'\hookrightarrow M$ 的指数同为 $[N':\varphi(N)]=d$（对整数矩阵取行列式绝对值）。实线性映射 $\varphi_\mathbb R$ 可逆，设它与扇面相容，见第五十章。

**定理。** 对应态射 $f:X_\Sigma\to X_\Delta$ 有限，当且仅当
$$
 \Sigma=\{\varphi_\mathbb R^{-1}(\tau):\tau\in\Delta\}.
 \tag{52.5}
$$

先证充分性。对每个目标锥 $\tau$，其图 $U_\tau$ 的逆像由第五十章轨道公式刻画：它是源中锥的图之并，这些锥的最小目标锥是 $\tau$ 的面，等价于其像包含于 $\tau$。在 (52.5) 下，这些锥恰是 $\varphi_\mathbb R^{-1}(\tau)$ 的各面。因较小面图为满锥图的开子集，逆像就是 $U_{\varphi_\mathbb R^{-1}(\tau)}$。其坐标环映射正是 52.1 的包含，故各图上有限，整体有限。

再证必要性。假设 $f$ 有限。它在稠密环面上的限制由 (52.2) 有限、满射，所以 $f$ 为支配态射。每个非空 $U_\tau$ 的逆像是含源环面的仿射开集，且有限于 $U_\tau$。记其坐标环为 $E$，函数域为 $L=k(X_\Sigma)$。此开集正规整（源由正规单子环粘成），故 $E$ 在 $L$ 中整闭。由有限性，$E$ 整于 $A=k[\tau^\vee\cap M']$。同 52.3 的双向论证，$E$ 恰等于 $A$ 在 $L$ 中的整闭包。在 $\varphi_\mathbb R$ 识别的实空间内，(52.4) 说明
$$
 E=k[\tau^\vee\cap M].
$$
于是该逆像与 $U_{\varphi_\mathbb R^{-1}(\tau)}$ 同构，且同构在源稠密环面上为恒等映射。

另一方面，该逆像的扇面恰为 $\{\sigma\in\Sigma:\varphi_\mathbb R(\sigma)\subseteq\tau\}$，仍由第五十章轨道公式得到。应用第五十章的延拓充要条件于上面的同构及其逆（都在环面上为恒等映射）：这个子扇面的每个锥都包含在 $\varphi_\mathbb R^{-1}(\tau)$ 中；而后者也包含于子扇面的某个锥中。因此子扇面含有整个 $\varphi_\mathbb R^{-1}(\tau)$。扇面公理说明其余锥必须是它的面，且所有面都在扇面中。这对各 $\tau$ 成立；任意源锥都包含于某个目标锥的逆像，故 (52.5) 成立。

**边界例子。** 恒等格映射把第一象限的射线 $(1,1)$ 细分态射映至原始第一象限。它在稠密环面上次数一，但违反 (52.5)，不是有限态射；事实上例外纤维为 $\mathbb P^1$。这解释了为什么支配、适当且泛型有限并不自动给出有限态射。

## 52.5 环面核与特征的影响

利用整数矩阵的 Smith 标准形，可以对格基作整数可逆变换，使 $\varphi$ 表为对角矩阵
$$
 \operatorname{diag}(d_1,\ldots,d_n),\qquad
 d_i>0,\quad d_i\mid d_{i+1},\quad \prod_i d_i=d.
$$
则环面态射在这些坐标下写为 $(x_1,\ldots,x_n)\mapsto(x_1^{d_1},\ldots,x_n^{d_n})$，核群概形为
$$
 \mu_{d_1}\times\cdots\times\mu_{d_n},
 \qquad
 \mu_a=\operatorname{Spec}k[t,t^{-1}]/(t^a-1).
 \tag{52.6}
$$
商环有长度 $a$，因为 $t^a-1$ 首一且常数项非零，使得 $t$ 自动可逆。由此整个核的长度为 $d$。若 $k$ 代数闭且特征 $p>0$，写 $d_i=p^{r_i}u_i$ 且 $p\nmid u_i$，则
$$
 t^{d_i}-1=(t^{u_i}-1)^{p^{r_i}}.
$$
$t^{u_i}-1$ 有 $u_i$ 个简单根，故核只有 $\prod_i u_i$ 个几何点，每个点的局部长度为 $\prod_i p^{r_i}$。特征零下以 $u_i=d_i,r_i=0$ 解读。这样即可区分格指数、核的方案长度、以及几何点数。

若 $d$ 与基域特征互素，则环面态射是有限 étale 的。可在对角坐标下直接验证：每个 $t^a-v$ 在商环中导数为 $at^{a-1}$，是单位，且各多项式首一给予自由模。因此由标准有限 étale 判据，每个坐标乘方有限 étale，取乘积仍有限 étale。延拓到整个扇面簇后，边界处可能出现分歧，这是下一章的内容。

## 习题

<div data-mb-exercise="ch52-ex01">

设 $M' = 3\mathbb Z\subset M=\mathbb Z$，取非负实射线为锥。分别写出 $A,B$ 及一个 $A$-模基，并计算对应函数域次数与零点上纤维的坐标环。

</div>

<div data-mb-exercise="ch52-ex02">

设 $M'=\{(a,b)\in\mathbb Z^2:a+b\equiv0\pmod2\}$，$M=\mathbb Z^2$，对偶锥为第一象限。给出 $A,B$ 的具体多项式环表示，证明 $B$ 由 $1,x,y$ 作为 $A$-模生成，并说明 $A$ 在 $k(x,y)$ 内的正规化。

</div>

<div data-mb-exercise="ch52-ex03">

取整数格矩阵 $\begin{pmatrix}2&1\\0&3\end{pmatrix}$。计算格指数、Smith 标准形及环面核长度，并分别在代数闭的特征二及特征三基域上计算几何核点数。

</div>

<div data-mb-exercise="ch52-ex04">

设目标扇面为 $\mathbb P^1\times\mathbb P^1$ 的四象限扇面；格映射为 $\operatorname{diag}(2,3)$。证明源取同一四象限扇面时态射有限，并计算其在普通仿射图上的坐标映射。若源第一象限额外加入射线 $(1,1)$，此态射还有限吗？

</div>

<div data-mb-exercise="ch52-ex05">

取第一象限扇面中的恒等格映射，以新增射线 $(2,1)$ 的源扇面细分映向原扇面。说明该态射为何不有限，并用第五十、五十一章的轨道与商扇面公式识别新增射线的轨道闭包及其像。

</div>
