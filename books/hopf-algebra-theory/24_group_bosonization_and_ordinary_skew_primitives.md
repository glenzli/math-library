# 第二十四章　把编织藏到群元素里：玻色化与斜本原元

在上一章，余乘不是映到普通张量积代数，而是映到一个交换时会读群标签的张量积。若把这些标签也当作代数元素，我们能否在普通张量积里得到同样的结构？答案是可以，但必须同时改两件事：乘法中让群元素作用于右边因子，余乘中则把右边部分的次数写到第一槽。这样得到的普通 Hopf 代数会把原来的编织本原元变成斜本原元。

## 24.1 乘法保留作用，余乘写入次数

设 $G$ 为任意群，$R$ 已经是上一章分次编织中的 Hopf 代数：其结构映射保持群次数和群作用，余乘 $\Delta_R$ 对编织张量积乘法保乘法。用符号 $a\#g$ 表示 $a\otimes g$ 在向量空间 $R\otimes k[G]$ 中的元素。写 $\Delta_R(a)=\sum a_{(1)}\otimes a_{(2)}$ 时可以把两槽各自进一步按群次数分解，含次数的求和都按这种齐次分量来读。

**定理 24.1（群代数上的玻色化）。** 以下给 $R\otimes k[G]$ 一个普通 Hopf 代数结构，记为 $R\#k[G]$：
$$
\begin{aligned}
(a\#g)(b\#h)&=a(g\cdot b)\# gh,\\
\Delta(a\#g)&=\sum \bigl(a_{(1)}\# |a_{(2)}|_Gg\bigr)\otimes
                         \bigl(a_{(2)}\#g\bigr),\\
\varepsilon(a\#g)&=\varepsilon_R(a).
\end{aligned}
$$
单位为 $1\#e$，齐次 $a$ 的反极为
$$
S(a\#g)=(1\#g^{-1}|a|_G^{-1})(S_R(a)\#e).
$$

**证明（结合、余结合及余单位）。** 对乘法，两种结合方式在 $a\#g,b\#h,d\#s$ 上都给 $a(g\cdot b)((gh)\cdot d)\# ghs$，单位也直接成立。对余乘，将两种迭代的 $\Delta_R$ 用余结合律写成 $\sum a_{(1)}\otimes a_{(2)}\otimes a_{(3)}$。由于各槽次数相乘还原该块原来的次数，普通余乘的两种迭代都变为
$$
\sum
(a_{(1)}\# |a_{(2)}|_G|a_{(3)}|_Gg)\otimes
(a_{(2)}\# |a_{(3)}|_Gg)\otimes
(a_{(3)}\#g).
$$
取右槽的余单位时，只有 $|a_{(2)}|_G=e$ 能贡献；取左槽的余单位时，剩余群元素本来就是 $g$。两边均由 $R$ 的余单位恢复 $a\#g$。

**证明（余乘与乘法相容）。** 记 $u=|a_{(2)}|_G$、$v=|b_{(2)}|_G$，并看两份余乘的某对齐次分量。由于 $\Delta_R$ 作用等变，且目标乘法中左张量的第二槽需跨过右张量的第一槽，计算 $\Delta_R(a(g\cdot b))$ 得相应项
$$
a_{(1)}((ug)\cdot b_{(1)})\otimes a_{(2)}(g\cdot b_{(2)}).
$$
第二槽的次数为 $ugvg^{-1}$，再乘新群元素 $gh$ 就是 $ugvh$。另一方面，先在普通张量积中乘 $\Delta(a\#g)$ 与 $\Delta(b\#h)$，第一槽的群元素也恰为 $(ug)(vh)=ugvh$，第一槽的作用者是 $ug$；第二槽的群元素是 $gh$，作用者是 $g$。两种结果逐项相同。余单位保乘法来自 $\varepsilon_R(g\cdot b)=\varepsilon_R(b)$；单位的余乘显然是两个单位的张量。

**证明（两边的卷积逆）。** 设 $a$ 齐次，其余乘某项次数为 $u,v$，所以 $uv=|a|_G$。反极作用于第一槽后再乘第二槽，得到
$$
(1\#g^{-1}|a|_G^{-1})\,(S_R(a_{(1)})a_{(2)}\#g).
$$
求和由 $S_R$ 的卷积逆性质化为 $\varepsilon_R(a)(1\#e)$，因为 $\varepsilon_R(a)\ne0$ 时 $|a|_G=e$。反过来将反极施于第二槽，由 $(1\#vg)(1\#g^{-1}v^{-1})=1\#e$，该乘积直接化为 $(a_{(1)}S_R(a_{(2)})\#e)$；求和同样为 $\varepsilon_R(a)(1\#e)$。两边均已验证，证毕。

经典的一般构造可参见 [Majid，Cross Products by Braided Groups and Bosonization](https://www.sciencedirect.com/science/article/pii/S0021869384710118)。本章只处理群代数情形，上述计算不要求 $G$ 有限或交换。

## 24.2 能投影回群代数，却不是普通张量积 Hopf 代数

**命题 24.2（投影及右余不变元）。** 映射
$$
i:k[G]\longrightarrow R\#k[G],\quad g\mapsto1\#g,\qquad
\pi:R\#k[G]\longrightarrow k[G],\quad a\#g\mapsto\varepsilon_R(a)\,g
$$
是 Hopf 映射，且 $\pi i$ 是恒等。满足 $(\mathrm{id}\otimes\pi)\Delta(z)=z\otimes e$ 的元素，恰为 $R\#e$。

**证明。** 代入定理各式，$1\#g$ 是群状元并保持群乘法，故 $i$ 是 Hopf 映射。对 $\pi$，乘法相容来自余单位保乘及作用等变。计算两槽同时取 $\pi$ 时，能留下的项都有 $\varepsilon_R(a_{(2)})\ne0$，所以 $|a_{(2)}|_G=e$；由 $\sum \varepsilon_R(a_{(1)})\varepsilon_R(a_{(2)})=\varepsilon_R(a)$ 得 $\varepsilon_R(a)\,g\otimes g$。单位、余单位显然保持，而反极相容由反极的卷积逆唯一性得出。$\pi i=\mathrm{id}$ 直接成立。同样只在右槽取 $\pi$，得到 $(a\#g)\otimes g$。按 $k[G]$ 的群元素基比较系数，余不变条件只允许 $g=e$。

乘法可以由两份子空间恢复，因为 $(a\#e)(1\#g)=a\#g$；但是 $R\#e$ 通常不在普通余乘下封闭。余乘接走次数这一步，正是为什么单拆出这一份不能把它当成普通 Hopf 子代数。

## 24.3 秩一例子：本原元多出一份群元素

令 $G$ 是阶为 $N$ 的循环群，生成元 $g_0$ 的特征标值 $q=\chi(g_0)$ 阶为 $d\ge2$（故 $d\mid N$），并取上一章的 $R=k[x]/(x^d)$。写 $X=x\#e,\ \gamma=1\#g_0$。直接代入可得
$$
\gamma^N=1,\quad X^d=0,\quad \gamma X=q X\gamma,\qquad
\Delta(X)=X\otimes1+\gamma\otimes X,\quad
\Delta(\gamma)=\gamma\otimes\gamma.
$$
因此 $X$ 是 $(\gamma,1)$ 斜本原元，这里的命名以所写方程为准。$X^a\gamma^b$（$0\le a<d,\;0\le b<N$）对应张量积基，故维数恰为 $dN$，三个代数关系已经足够：它们可把任意字重排到这些基向量的线性组合。当 $d=N$ 时，这就是[第十七章](17_taft_algebra_and_frobenius_nakayama.md)中的 Taft 代数。若只看乘法关系，可能以为这里不过是截断多项式旁加一个作用；余乘和余不变元的计算才说明编织去了哪里。

## 习题

<div data-mb-exercise="ch24-ex01">

取 $N=4,d=2$。列出所得 Hopf 代数的一组基，并直接计算 $\Delta(X\gamma^2)$ 与 $S(X\gamma^2)$。

</div>

<div data-mb-exercise="ch24-ex02">

在秩一例中，计算一般 $\Delta(X^a\gamma^b)$（$0\le a<d$）。用上一章的 $C_{a,j}(q)$ 写结果，并说明 $q$ 因子来自哪两个普通张量乘积的交错。

</div>

<div data-mb-exercise="ch24-ex03">

在秩一例中，同时求右余不变元空间与左余不变元空间；左边定义为 $(\pi\otimes\mathrm{id})\Delta(z)=e\otimes z$。求两空间的交。

</div>

<div data-mb-exercise="ch24-ex04">

求 $S^2(X),S^2(\gamma)$，再决定反极 $S$ 的阶。特别说明为什么在 $d$ 为奇数时不能仅由 $S^2$ 的阶读出答案。

</div>

<div data-mb-exercise="ch24-ex05">

取 $G$ 为二阶群，非平凡元为 $g_0$。令 $R=k[x]$，群作用平凡，但令 $x$ 的群次数为 $g_0$。证明玻色化的代数是普通张量积代数，然而其 Hopf 代数不是两个原来余交换的 Hopf 代数的普通张量积。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
