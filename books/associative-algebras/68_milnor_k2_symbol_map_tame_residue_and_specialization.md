# 第六十八章　Milnor K₂、符号映射及温和剩余

上一章的符号 Brauer 类对两个域乘法参数分别双线性，并满足 Steinberg 消失关系 $\{a,1-a\}=0$。这一组规则可抽象成一个独立于矩阵代数的阿贝尔群，称为 Milnor $K_2$；符号代数则给出它到 Brauer 群的自然映射。本章还研究离散赋值下的温和剩余与专门化：通过把符号里的均匀化元剥掉，可以检验某些符号类确实非零，并证明迭代 Laurent 域中不同变量对构成独立的模幂次符号。这为继续研究更高 Milnor K 群及范数剩余定理提供一个完全可计算的起点。

## 68.1 由生成元和关系定义 Milnor K₂

设 $F$ 为任意域。将乘法群 $F^\times$ 视为阿贝尔群，取其在 $\mathbb Z$ 上的张量积。定义
$$
 K_2^M(F)=
 (F^\times\otimes_\mathbb ZF^\times)/
 \langle a\otimes(1-a):a\ne0,1\rangle.
 \tag{68.1}
$$
令 $\{a,b\}$ 表示 $a\otimes b$ 的商类，目标群采用加法记号。因此双线性和附加关系为
$$
 \begin{aligned}
 \{ab,c\}&=\{a,c\}+\{b,c\},\\
 \{a,bc\}&=\{a,b\}+\{a,c\},\\
 \{a,1-a\}&=0\qquad(a\ne0,1).
 \end{aligned}
 \tag{68.2}
$$
乘法单位在任一参数上都给零，因为 $\{1,b\}=\{1\cdot1,b\}=2\{1,b\}$，两边相减即零；第二参数同理。因此取倒数相当于取负，如 $\{a^{-1},b\}=-\{a,b\}$。此定义是一个阿贝尔群的生成关系描述，未假定任何符号的反对称性，后者将在下一节由这些关系推导。

若 $B$ 是任意阿贝尔群，而一个映射 $F^\times\times F^\times\to B$ 对两个参数分别为群同态并消去所有 $(a,1-a)$，则按张量积与商群的泛性质，它唯一诱导群同态 $K_2^M(F)\to B$。这个观察是把符号代数、赋值剩余等计算放在同一框架中的依据。

## 68.2 反对称性不是额外假设

**引理。** 在 $K_2^M(F)$ 中，对任意 $a,b\in F^\times$，
$$
 \boxed{\{a,a\}=\{a,-1\},\qquad
 \{a,-a\}=0,\qquad \{a,b\}=-\{b,a\}.}
 \tag{68.3}
$$

**证明。** 若 $a=1$，前两个式子显然成立。若 $a\ne1$，对 $a^{-1}$ 应用 Steinberg 关系：
$$
 0=\{a^{-1},1-a^{-1}\}=-\{a,1-a^{-1}\}.
$$
因为 $1-a^{-1}=(-1)(1-a)a^{-1}$，用双线性展开右边，得
$$
 0=\{a,-1\}+\{a,1-a\}-\{a,a\}
   =\{a,-1\}-\{a,a\}.
$$
所以第一个等式成立。于是
$$
 \{a,-a\}=\{a,-1\}+\{a,a\}=2\{a,-1\}=\{a,1\}=0.
$$
为了得到反对称性，对 $ab$ 用刚证明的第二式，并写 $-ab=(-a)b$：
$$
 \begin{aligned}
 0=\{ab,-ab\}
 &=\{a,-a\}+\{a,b\}+\{b,-a\}+\{b,b\}\\
 &=\{a,-a\}+\{b,-b\}+\{a,b\}+\{b,a\},
 \end{aligned}
$$
其中最后一步将 $\{b,-a\}=\{b,-1\}+\{b,a\}$ 的第一项和 $\{b,b\}$ 合并。前两项为零，因此 $\{a,b\}+\{b,a\}=0$。证毕。

应当注意反对称性不等价于每个对角符号都为零：由第一式，对角符号等于一个被二消去的符号 $\{a,-1\}$，可能仍非零。只有在 $-1=1$ 的特征二情形，或在某些已知 $-1$ 为相关幂次的模幂商群中，才能进一步得出相应的对角符号消失。

## 68.3 到 Brauer 群的符号映射

固定整数 $m\ge2$，假设 $\operatorname{char}F\nmid m$，且 $F$ 含原始 $m$ 次单位根 $\zeta$。上一章已证明符号代数 $S(a,b)$ 的 Brauer 类在两个参数上分别双线性，并满足 $[S(a,1-a)]=0$；而且每个类被 $m$ 消去。故由 68.1 的泛性质，得到唯一群同态
$$
 \boxed{s_{m,\zeta}:K_2^M(F)/mK_2^M(F)
 \longrightarrow\operatorname{Br}(F)[m],\qquad
 \{a,b\}\longmapsto[S(a,b)].}
 \tag{68.4}
$$
这里 $\operatorname{Br}(F)[m]=\{\alpha:m\alpha=0\}$，而左边是按全部符号类的 $m$ 倍取商后的群。原始单位根的选择参与了符号代数关系 $yx=\zeta xy$，因此在记号中保留它。反对称性与幂次关系在两边均相容，故计算中可直接使用 Milnor 符号代数规则。

本章自己建立了映射的良定义性，但并未由此证明它一般为同构。更强的 **外部输入定理（Merkurjev–Suslin 范数剩余同构，次数二）** 是：若 $m$ 与域特征互素，则范数剩余映射
$$
 K_2^M(F)/m\longrightarrow H^2(F,\mu_m^{\otimes2})
$$
是同构。其中右边为连续 Galois 上同调，$\mu_m$ 为可分闭包中的 $m$ 次单位根模。在 $F$ 含原始 $m$ 次单位根时，固定该单位根把 $\mu_m^{\otimes2}$ 识别为 $\mu_m$，再经 Kummer 正合列识别 $H^2(F,\mu_m)$ 与 $\operatorname{Br}(F)[m]$；由此符号代数映射（等价地，若采用相反的循环实施约定则是其负）为同构。来源为 A. S. Merkurjev 与 A. A. Suslin 的论文 *K-cohomology of Severi-Brauer varieties and the norm residue homomorphism*，Mathematics of the USSR-Izvestiya 21 (1983)。该证明涉及比本章一般交换代数更深的代数 K 理论，故这里只精确陈述为外部定理，不宣称本章双线性论证已包含其证明。下文的剩余与独立性计算不依赖它。

## 68.4 离散赋值下的温和剩余

设 $F$ 上有一个离散赋值 $v:F^\times\to\mathbb Z$，且值群是整个 $\mathbb Z$。记其赋值环 $\mathcal O=\{x\in F:v(x)\ge0\}$（包括零），极大理想 $\mathfrak p=\{x:v(x)>0\}$，剩余域 $\kappa=\mathcal O/\mathfrak p$。一个 $v$ 值为一的元素 $\pi$ 称为均匀化元。对单位元 $u\in\mathcal O^\times$，记 $\overline u$ 为其非零剩余类。对任意 $a,b\in F^\times$，写 $r=v(a),s=v(b)$，定义
$$
 \partial_v\{a,b\}
   =(-1)^{rs}\overline{a^s/b^r}\in\kappa^\times.
 \tag{68.5}
$$
因为 $v(a^s/b^r)=sr-rs=0$，括号内确为单位元，其剩余类良定义。目标使用乘法记号。表达式没有选取均匀化元，因此定义若能下降，将与均匀化元无关。

此表达式对两个参数分别乘法：例如把 $a$ 替换为 $aa'$，其值 $r+r'$，符号 $(-1)^{(r+r')s}$ 拆成两个符号，剩余比值也相乘；第二参数的检查同样是将 $s$ 替换为 $s+s'$。关键是检验 Steinberg 关系。对 $a\ne0,1$，分三种情形：

- 若 $v(a)>0$，则 $v(1-a)=0$ 且 $\overline{1-a}=1$，故 (68.5) 给一。
- 若 $v(a)=0$，则 $v(1-a)\ge0$。两值均为零时括号为一；若 $v(1-a)>0$，则 $\bar a=1$，剩余 $\bar a^{v(1-a)}=1$，符号也为一。
- 若 $v(a)<0$，则 $v(1-a)=v(a)=r$，且 $a/(1-a)$ 是单位，剩余为 $-1$，因为 $a/(1-a)=(a^{-1}-1)^{-1}$，其中 $v(a^{-1})>0$。所以
$$
 (-1)^{r^2}\overline{(a/(1-a))^r}
 =(-1)^{r^2+r}=1
$$
（$r$ 可以为负，但 $r(r+1)$ 仍为偶数）。

因此 (68.5) 消去 Steinberg 关系，良定义地给出群同态
$$
 \boxed{\partial_v:K_2^M(F)\longrightarrow\kappa^\times.}
 \tag{68.6}
$$
这称为温和符号（tame symbol）或温和剩余。它具有标准计算公式
$$
 \partial_v\{u,w\}=1,\qquad
 \partial_v\{u,\pi\}=\bar u,\qquad
 \partial_v\{\pi,u\}=\bar u^{-1},
 \quad u,w\in\mathcal O^\times.
$$
每个 $\kappa^\times$ 中元素均可由某个 $u\in\mathcal O^\times$ 提升（代表非零剩余类的环元素即为单位），所以第二式也证明 $\partial_v$ 满射。取模 $m$ 时，$\partial_v(m\eta)=(\partial_v\eta)^m$，故 (68.6) 诱导
$$
 K_2^M(F)/m\longrightarrow\kappa^\times/(\kappa^\times)^m.
 \tag{68.7}
$$
这给出一个检验模 $m$ 符号非零的直接方法。

## 68.5 专门化同态与迭代 Laurent 域的独立符号

除了余数同态，选择均匀化元 $\pi$ 后还可以定义一个专门化同态。对 $a\in F^\times$ 令
$$
 \operatorname{ac}_\pi(a)=\overline{a\pi^{-v(a)}}\in\kappa^\times.
$$
它对乘法保持，因为 $v(ab)=v(a)+v(b)$。考虑符号映射
$$
 \{a,b\}\longmapsto
       \{\operatorname{ac}_\pi(a),\operatorname{ac}_\pi(b)\}
       \in K_2^M(\kappa).
$$
它继承双线性；检查 Steinberg 关系仍可分类处理。若 $v(a)>0$，$\operatorname{ac}_\pi(1-a)=1$，符号为零。若 $v(a)=0,v(1-a)>0$，$\operatorname{ac}_\pi(a)=1$，仍为零。若两者值均为零，两个角分量恰为 $\bar a$ 和 $1-\bar a$，两者非零，符号为零。最后若 $v(a)<0$，二者值相同且
$$
 \operatorname{ac}_\pi(1-a)=-\operatorname{ac}_\pi(a),
$$
因为 $1-a$ 的最低值项来自 $-a$。由 (68.3) 中 $\{u,-u\}=0$，对应符号仍为零。故有良定义同态
$$
 s_\pi:K_2^M(F)\longrightarrow K_2^M(\kappa).
 \tag{68.8}
$$
和温和剩余不同，它的定义一般依赖均匀化元（比如改变 $\pi$ 一个单位倍数会改变角分量）。在 Laurent 级数域 $F=K((t))$ 中，取外层赋值与 $\pi=t$，剩余域为 $K$；对任何 $a\in K^\times$，角分量为 $a$ 本身。因此系数域嵌入诱导的 $K_2^M(K)\to K_2^M(F)$ 与 $s_t$ 复合为恒等，在模 $m$ 商群上亦如此。

现在取
$$
 F=k((t_1))\cdots((t_{2r})),\qquad
 \xi_i=\{t_{2i-1},t_{2i}\}\in K_2^M(F)/m,
 \quad 1\le i\le r.
$$
这里 $m\ge2$；独立性证明本身不要求原始单位根或特征限制。考察最外层 $t_{2r}$ 的离散赋值，剩余域 $K=k((t_1))\cdots((t_{2r-1}))$。前 $r-1$ 个符号的两个参数均为此赋值下的单位，故剩余为一。最后一个符号的剩余为 $t_{2r-1}$ 的类。若整数线性组合 $\sum_i c_i\xi_i=0$ 在模 $m$ 群中成立，则由 (68.7) 必有 $t_{2r-1}^{c_r}\in(K^\times)^m$。对 $K$ 再取最外层 $t_{2r-1}$ 赋值，得到 $m\mid c_r$。

因此可从关系中去掉最后一个符号。对残余关系先用 $s_{t_{2r}}$，再用 $s_{t_{2r-1}}$，其他变量都是对应系数域的元素，所以两个专门化都保持这些符号。于是残余关系下降到 $k((t_1))\cdots((t_{2r-2}))$。对 $r$ 归纳即可得到 $m\mid c_i$ 对所有 $i$ 成立。这证明
$$
 (\mathbb Z/m\mathbb Z)^r\hookrightarrow K_2^M(F)/m,
 \qquad (c_i)_i\longmapsto\sum_i c_i\xi_i
$$
为单射。这个结果只依赖显式的剩余与专门化构造，不依赖外部范数剩余同构定理。若 $k$ 含所需原始单位根且特征不整除 $m$，经 (68.4) 这些符号映为前章所讨论的 Kummer 符号 Brauer 类；但模 $m$ 符号群的独立性本身仍不应被单独当作 Brauer 群独立性的证明，除非另用符号代数的分裂判据或外部的单射定理。

## 习题

<div data-mb-exercise="ch68-ex01">

从 (68.2) 直接证明 $\{a,b^{-1}\}=-\{a,b\}$ 与 $2\{a,-1\}=0$，并说明当 $F$ 特征二时所有对角符号为何消失。

</div>

<div data-mb-exercise="ch68-ex02">

在 $F=k((t))$ 上取通常离散赋值。对 $u,w\in k^\times$ 与任意整数 $r,s$，计算 $\partial_v\{t^r u,t^s w\}$ 以及 $s_t\{t^ru,t^sw\}$。

</div>

<div data-mb-exercise="ch68-ex03">

对 $F=k((t))$ 中的 $a=t^{-2}$，直接用 (68.5) 验证 $\partial_v\{a,1-a\}=1$，显式解释负赋值情形中的符号因子。

</div>

<div data-mb-exercise="ch68-ex04">

设 $F=k((t))$，$k$ 中有一个不是 $m$ 次幂的非零元素 $u$。证明 $\{u,t\}$ 在 $K_2^M(F)/m$ 中非零，并说明若 $u$ 为 $m$ 次幂会发生什么。

</div>

<div data-mb-exercise="ch68-ex05">

令 $F=k((t_1))((t_2))((t_3))((t_4))$，$m=4$。证明两个符号 $\{t_1,t_2\}$、$\{t_3,t_4\}$ 在模四 Milnor $K_2$ 中独立，明确写出消去外层符号时的剩余与专门化步骤。

</div>
