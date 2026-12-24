# 第五十一章　A₂ 型 Nichols 代数的玻色化：群状元与斜本原元的完整描述

上一章构造了维数 $N^3$ 的 A₂ 型 Nichols 编织 Hopf 代数。编织乘法把交换两个齐次元素产生的相位直接放在张量积中。若将相位改由群元素实施，就可以得到一个普通 Hopf 代数：原本原生成元变成斜本原元，混合根元的余乘则带有一项明确的群标签。本章给出玻色化的基与关系，并用分次余乘完整分类其中的群状元和所有斜本原元，为后面的幂提升构造提供可直接操作的结构。

## 51.1 将对角编织实现为有限群分次

固定特征零的域 $k$、原始 $N$ 次单位根 $q\in k^\times$，$N\ge2$。设
$$
 G=\langle g,h\mid g^{MN}=h^{MN}=1,\ gh=hg\rangle
 \cong C_{MN}\times C_{MN},
 \qquad M\ge1.
$$
将上一章的生成元 $x,y$ 的群次数分别定义为 $g,h$。令 $G$ 对它们作用
$$
 \begin{array}{c|cc}
 &x&y\\\hline
 g&q x&y\\
 h&q^{-1}x&q y
 \end{array}
 \tag{51.1}
$$
这些作用的阶整除 $N$，所以与 $g,h$ 的 $MN$ 阶关系相容。由于 $G$ 交换，群作用保持群分次。在群分次作用的 Yetter–Drinfeld 空间中，齐次元素 $r$ 跨越 $r'$ 时让它的群次数作用于 $r'$，故生成元的编织系数恰是
$$
 \chi(x,x)=q,\quad\chi(x,y)=1,\quad
 \chi(y,x)=q^{-1},\quad\chi(y,y)=q
$$
，与第四十九、五十章相同。混合根元 $z=xy-yx$ 群次数为 $gh$，且 $g\cdot z=qz,h\cdot z=z$。

记上一章的截断 Nichols 编织 Hopf 代数为 $R_N$。它的正规基为 $x^az^by^c$（$0\le a,b,c<N$），群次数为 $g^{a+b}h^{b+c}$，总次数为 $a+2b+c$。PBW 指数的双次数仍保留每个生成元的出现数，它不应与取值在有限群 $G$ 中的次数混淆。

## 51.2 玻色化的定义、生成关系与基

利用第二十四章的群玻色化构造，定义普通 Hopf 代数
$$
 H=R_N\#kG.
$$
其向量空间为 $R_N\otimes_k kG$，元素写作 $r\#a$（$a\in G$）。乘法及余乘公式为
$$
 (r\#a)(u\#b)=r(a\cdot u)\#ab,
 \qquad
 \Delta_H(r\#a)=\sum (r_{(1)}\#g_{r_{(2)}}a)
                         \otimes (r_{(2)}\#a).
 \tag{51.2}
$$
第二式将编织余乘 $\Delta_R(r)=\sum r_{(1)}\otimes r_{(2)}$ 的右槽分解成群齐次项，$g_{r_{(2)}}$ 表示该项的群次数。此时第二式是普通张量积上的余乘，不再使用编织乘法；群作用和标签正好吸收了原编织因子。这是第二十四章已经验证的普通 Hopf 代数构造，下面将它展开到 A₂ 型生成元。

将 $1\#g,1\#h$ 简写为 $g,h$，$x\#1,y\#1,z\#1$ 简写为 $X,Y,Z$。从 (51.1)、(51.2) 得
$$
 \begin{gathered}
 g^{MN}=h^{MN}=1,\quad gh=hg,\quad
 gX=qXg,\quad hX=q^{-1}Xh,\quad
 gY=Yg,\quad hY=qYh,\\
 gZ=qZg,\quad hZ=Zh,\quad
 ZX=q^{-1}XZ,\quad YZ=q^{-1}ZY,\quad YX=XY-Z,\\
 X^N=Y^N=Z^N=0.
 \tag{51.3}
 \end{gathered}
$$
这些关系给出 $H$ 的完整代数呈示：首先将所有群元移至右侧，再对 $X,Z,Y$ 用上一章的正规关系及截断，可以得到下面的张成集合。另一方面它在 (51.2) 的向量空间分解中恰对应 $R_N$ 与 $kG$ 的张量基，因此其元素独立。故呈示不隐藏额外的线性关系，标准基为
$$
 \boxed{\{X^aZ^bY^c g^i h^j:
 0\le a,b,c<N,\ 0\le i,j<MN\}.}
 \tag{51.4}
$$
维数等于 $N^3(MN)^2=M^2N^5$。当 $M=1$ 时为最小这一组群次数实现下的 $N^5$ 维代数；取更大的 $M$ 将允许下一章中不为零的中心群幂。

## 51.3 余乘与反极的显式公式

$g,h$ 为群状元，所以 $\Delta(g)=g\otimes g$、$\Delta(h)=h\otimes h$。原编织本原元给出普通斜本原元：
$$
 \Delta(X)=X\otimes1+g\otimes X,qquad
 \Delta(Y)=Y\otimes1+h\otimes Y.
$$
对 $Z=XY-YX$，可以直接将 (51.2) 应用于 $\Delta_R(z)=z\otimes1+1\otimes z+s x\otimes y$，其中 $s=1-q^{-1}$。得到
$$
 \boxed{\Delta(Z)=Z\otimes1+gh\otimes Z+s Xh\otimes Y.}
 \tag{51.5}
$$
也可以不借助一般公式而直接在普通张量积中展开：中间项中 $gY\otimes X=Yg\otimes X$ 抵消，而 $Xh\otimes Y-hX\otimes Y=(1-q^{-1})Xh\otimes Y$，恰保留第三项。这个核对显示第三项非随意加入，而是群元素对生成元非平凡作用的结果。

余单位在 $g,h$ 上取一，在 $X,Y,Z$ 上取零。由斜本原元的卷积逆，
$$
 S(X)=-g^{-1}X,\qquad S(Y)=-h^{-1}Y,
 \qquad S(g)=g^{-1},\quad S(h)=h^{-1}.
$$
应用 $m(S\otimes\operatorname{id})\Delta(Z)=0$，
$$
 S(Z)+(gh)^{-1}Z+s S(Xh)Y=0.
$$
因反极反乘法，$S(Xh)=S(h)S(X)=-h^{-1}g^{-1}X$，所以
$$
 S(Z)=-(gh)^{-1}Z+s(gh)^{-1}XY
      =(gh)^{-1}(YX-q^{-1}XY).
 \tag{51.6}
$$
这与直接对 $Z=XY-YX$ 应用反乘法的结果一致（把所需群元按 (51.3) 换序）。普通反极不再只是混合根元取负，这正是其余乘第三项对卷积逆的影响。

## 51.4 群状元为什么只能来自原群

给 $H$ 一个非负整数总次数分次：$g,h$ 次数零、$X,Y$ 次数一、$Z$ 次数二。所有给出的关系都满足这个分次，余乘也保持总次数，即
$$
 \Delta(H_d)\subseteq\bigoplus_{i+j=d} H_i\otimes H_j.
$$
设 $u\in H$ 为群状元，按定义 $\Delta(u)=u\otimes u$、$\varepsilon(u)=1$。写 $u=\sum_{d=0}^m u_d$，其中最高非零总次数项为 $u_m\ne0$。若 $m>0$，右边 $u\otimes u$ 在总次数 $2m$ 上含非零分量 $u_m\otimes u_m$（域上的非零纯张量不为零），而左边 $\Delta(u)$ 只含总次数至多 $m$ 的分量，矛盾。因此 $u$ 位于次数零部分 $H_0=kG$。

在群代数内，写 $u=\sum_{a\in G}c_a a$，则
$$
 \Delta(u)=\sum_a c_a a\otimes a,\qquad
 u\otimes u=\sum_{a,b}c_ac_b a\otimes b.
$$
比较不同 $a,b$ 的系数知不可能有两个不同位置的非零系数（因为系数域没有零因子）。于是 $u=c_aa$；余单位为一给 $c_a=1$。因此
$$
 \boxed{G(H)=G.}
 \tag{51.7}
$$
玻色化并没有产生新的群状元：所有高次元素尽管可能有复杂的余乘，但总次数条件阻止它们满足完全乘法型的余乘。

## 51.5 全部斜本原空间

对任意 $a,b\in G$，定义
$$
 P_{a,b}(H)=\{u\in H:\Delta(u)=u\otimes a+b\otimes u\}.
$$
我们的约定是 $X\in P_{1,g}(H)$、$Y\in P_{1,h}(H)$。按总次数分次，每个 $u$ 的各齐次分量也分别满足同一个斜本原方程，因为 $a,b$ 均为次数零且余乘保持总次数。下面分别处理次数零与正次数。

在次数零部分 $kG$ 中，若 $a\ne b$，有 $a-b\in P_{a,b}(H)$。比较群基张量系数可知所有其他群元的系数为零（对 $c\ne a,b$ 检查 $c\otimes c$），再对 $a\otimes b$ 或 $b\otimes a$ 比较，得到两个保留系数互为负数。因此 $P_{a,b}\cap H_0=k(a-b)$。若 $a=b$，只有 $a$ 的系数可能非零，但 $\Delta(ca)=ca\otimes a$，而右边等于 $2ca\otimes a$，故 $c=0$；所以统一写作 $k(a-b)$（允许零空间）。

设 $u$ 为总次数 $d>0$ 的斜本原元。由玻色化基的群代数分量分解，写
$$
 u=\sum_{c\in G}r_c\#c,\qquad r_c\in R_N(d).
$$
在 $\Delta_H(u)$ 的右槽总次数零分量中，编织余乘只提供每个 $r_c\otimes1$ 项，故该分量恰为 $\sum_c(r_c\#c)\otimes c$。而斜本原方程的同一分量为 $u\otimes a$。由群基独立，必须 $r_c=0$ 对所有 $c\ne a$，所以 $u=r\#a$。

将 $r$ 按群次数拆成 $r=\sum_{t\in G}r_t$。左槽总次数零的余乘分量为 $\sum_t ta\otimes(r_t\#a)$，而斜本原方程的对应分量为 $b\otimes(r\#a)$，故仅 $t=ba^{-1}$ 的分量可非零，$r$ 必属于该群次数。再取线性投影 $\rho:H\to R_N$，规定 $\rho(w\#c)=w$。对 $r\#a$ 的余乘使用 $\rho\otimes\rho$，(51.2) 说明它恰给 $\Delta_R(r)$；对斜本原方程则给 $r\otimes1+1\otimes r$。故 $r$ 是编织本原元。根据上一章的分类，编织本原空间恰为 $kx\oplus ky$。两者群次数分别为 $g,h$，彼此不同，所以仅在 $ba^{-1}=g$ 或 $h$ 时才有相应的正次数斜本原元，且只有次数一。

反过来，从 $Delta(Xa)=(Xa)\otimes a+(ga)\otimes Xa$ 以及 $Y$ 的对应公式可见上述候选确实斜本原。综上
$$
 \boxed{
 P_{a,b}(H)=k(a-b)
 \oplus\begin{cases}kXa,&b=ga,\\0,&\text{否则}\end{cases}
 \oplus\begin{cases}kYa,&b=ha,\\0,&\text{否则}.\end{cases}}
 \tag{51.8}
$$
这里次数零与次数一有直和，若出现多个条件也可分别记录（在所选群中 $g\ne h$，两非零一次条件不可能同时成立）。特别地混合根元 $Z$ 虽然群次数为 $gh$，却不是相应斜本原元；其余乘中的 $sXh\otimes Y$ 是非零障碍，和上面的分类一致。

## 习题

<div data-mb-exercise="ch51-ex01">

令 $N=3,M=2$。求玻色化代数 $H$ 的维数、群状元数，并写出三个根元的群次数及总次数。

</div>

<div data-mb-exercise="ch51-ex02">

直接从普通 Hopf 余乘 $\Delta(X),\Delta(Y)$ 展开 $\Delta(XY-YX)$，核对 (51.5) 中混合项的系数。

</div>

<div data-mb-exercise="ch51-ex03">

根据 (51.8)，求 $P_{1,g}(H),P_{1,h}(H),P_{1,gh}(H)$ 和 $P_{1,1}(H)$，说明 $Z$ 为何不在 $P_{1,gh}(H)$ 中。

</div>

<div data-mb-exercise="ch51-ex04">

设 $a=g^i h^j$。直接计算 $\Delta(Xa)$，并检查其次数一的斜本原类型。再计算 $S(Xa)$。

</div>

<div data-mb-exercise="ch51-ex05">

证明 $\rho:H\to R_N$ 的线性投影 $\rho(r\#a)=r$ 不必是代数同态，给出本章结构中的反例，并说明第 51.5 节为什么仍然能够用它检验编织本原性。

</div>
