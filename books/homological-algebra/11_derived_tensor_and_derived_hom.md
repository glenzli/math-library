# 第十一章　导出张量与导出 Hom

将 $\mathbb Z/p$ 与自身张量，普通张量给出一份 $\mathbb Z/p$。若将第一份改用两项自由模型再张量，乘 $p$ 变成零，于是还在次数 $-1$ 留下一份 $\mathbb Z/p$。这个复形记录的是导出张量。要使替换可重复使用，还要说明哪些复形张量后能保持拟同构，以及怎样把导出 Hom 的次数与普通 Ext 对齐。

## 11.1 复形上的张量与 Hom

本章固定交换含幺环 $R$。采用上链记号，定义

$$
(X\otimes_RY)^n=\bigoplus_{i+j=n}X^i\otimes_RY^j,\qquad
d(x\otimes y)=d_Xx\otimes y+(-1)^i x\otimes d_Yy\quad(x\in X^i).
$$

两个混合项的符号分别是 $(-1)^{i+1}$ 和 $(-1)^i$，故 $d^2=0$。内部 Hom 用积组合各次数的映射，因为一个分次映射可在每个次数上给出分量。其定义为

$$
\underline{\operatorname{Hom}}_R(X,Y)^n
=\prod_i\operatorname{Hom}_R(X^i,Y^{i+n}),\qquad
d\varphi=d_Y\varphi-(-1)^n\varphi d_X.
$$

再次施加微分后，$d_Y^2\varphi$ 与 $\varphi d_X^2$ 均为零，而 $d_Y\varphi d_X$ 的两个系数相反。零次循环是链映射，零次边界由链同伦给出，所以 $H^0\underline{\operatorname{Hom}}_R(X,Y)=\operatorname{Hom}_K(X,Y)$。更一般地，$n$ 次循环的条件相当于到 $Y[n]$ 的链映射。若循环为某个 $h$ 的边界，乘 $(-1)^n$ 后的 $h$ 便是到 $Y[n]$ 的零同伦。因此

$$
H^n\underline{\operatorname{Hom}}_R(X,Y)
\cong\operatorname{Hom}_K(X,Y[n]).
$$

复形张量的交换同构把 $x\otimes y$ 送到 $(-1)^{ij}y\otimes x$，其中 $x\in X^i$、$y\in Y^j$。先交换再微分时，$d_Yy\otimes x$ 与 $y\otimes d_Xx$ 的系数分别是 $(-1)^{ij}$ 和 $(-1)^{ij+j}$。先微分再交换时，相应系数为 $(-1)^{i+i(j+1)}$ 和 $(-1)^{(i+1)j}$，两组相等。交换两次恢复恒等。这个符号使任一侧的 K-平坦性都可用于保持拟同构。

**命题 11.1（复形的张量–Hom 伴随）**　逐项的赋值 $\gamma(x\otimes y)\leftrightarrow \big(x\mapsto(y\mapsto\gamma(x\otimes y))\big)$ 给出内部 Hom 的自然同构

$$
\underline{\operatorname{Hom}}_R(X\otimes_RY,Z)
\cong\underline{\operatorname{Hom}}_R(X,\underline{\operatorname{Hom}}_R(Y,Z)).
$$

**证明**　度数 $n$ 的 $\gamma$ 在 $X^i\otimes Y^j$ 上取值于 $Z^{i+j+n}$，右边对应于从 $X^i$ 到 Hom 复形的 $i+n$ 次分量的映射。逐项使用普通张量–Hom 伴随并把直和的 Hom 改写成积，得到分次同构。右边评价于 $x\in X^i$、$y\in Y^j$ 后，微分给出

$$
d_Z\gamma(x\otimes y)-(-1)^{i+n}\gamma(x\otimes d_Yy)
 -(-1)^n\gamma(d_Xx\otimes y),
$$

与左边的微分相同。同构因此保持循环与边界。证毕。

## 11.2 何时可以用逐项平坦复形计算

**定义 11.2（K-平坦）**　若对任意无环复形 $A$，复形 $P\otimes_R A$ 均无环，称 $P$ 为 K-平坦。

**命题 11.3**　有界上方且逐项平坦的复形为 K-平坦。对 K-平坦复形取张量保持拟同构。

**证明**　先设 $P$ 只有有限多个非零项。按次数从高向低加入分量，每个新滤过商是一项平坦模的移位。其与无环复形张量后无环，因为平坦模保持核、像与正合关系。这些短正合列逐次分裂，张量后仍逐次短正合，于是由第三章的长正合列归纳得 $P\otimes_R A$ 无环。一般有界上方 $P$ 是这些有限的下端截去复形的并。每个元素来自某个有限的部分，因为总张量在同一次数使用直和。一个循环在有限部分已经是循环，并在该部分就是边界，故结论成立。

若 $s:X\to Y$ 为拟同构，则 $C(s)$ 无环。映射 $P\otimes_R C(s)\to C(1_P\otimes s)$ 在 $P^i$ 的分量上将锥的第二坐标乘 $(-1)^i$，第一坐标保持。由两个微分的定义直接代入，第一坐标的跨分量项同为 $(-1)^i p\otimes s x$，第二坐标中两种次序的 $d_P$ 项同为 $(-1)^{i+1}d_Pp\otimes x$，$d_X$ 项同为 $-p\otimes d_Xx$。这给出锥的链同构。K-平坦性使其无环，由命题 3.3 得 $1_P\otimes s$ 为拟同构。证毕。

若 $X,Y$ 有界上方，取有界上方逐项投射替代 $P\to X$、$Q\to Y$，定义 $X\otimes_R^{\mathbf L}Y$ 为 $P\otimes_R Q$ 在导出范畴里的像。第九章的等价允许通过投射复形之间的链映射计算态射。第一变量的同伦 $h$ 张量上第二变量的恒等，给出同伦 $H(x\otimes y)=h(x)\otimes y$。若 $x$ 的次数为 $i$，$dH$ 中涉及 $d_Y y$ 的项为 $(-1)^{i-1}h(x)\otimes d_Yy$，$Hd$ 中对应项为 $(-1)^i h(x)\otimes d_Yy$。它们抵消，余下 $(d_Xh+hd_X)(x)\otimes y$。第二变量的同伦 $H(x\otimes y)=(-1)^i x\otimes h(y)$ 则用 $(-1)^i$ 和 $(-1)^{i+1}$ 抵消两项 $d_X x\otimes h(y)$，余下 $x\otimes(d_Yh+hd_Y)(y)$。

因此两份投射替代之间比较映射的同伦类决定张量后的态射；互为同伦逆的比较在张量后仍互逆。对普通复形的拟同构，可用命题 11.3 跳过一侧替代，例如 $P\otimes_RQ\to P\otimes_RY$。若 $X,Y$ 集中在次数零，$H^{-j}(X\otimes_R^{\mathbf L}Y)=\operatorname{Tor}_j^R(X,Y)$。

## 11.3 有界条件下的导出 Hom

设 $X$ 有界上方，取 $P\to X$ 为上节的投射替代。对任意 $Y$，用 $\underline{\operatorname{Hom}}_R(P,Y)$ 在导出范畴的像定义 $\mathbf R\underline{\operatorname{Hom}}_R(X,Y)$。若 $Y$ 还有下界，且 $P^i=0$ 对 $i>a$、$Y^j=0$ 对 $j<b$，则内部 Hom 在次数 $n<b-a$ 为零。

由第九章命题 9.3 的证明，$\operatorname{Hom}_K(P,-)$ 保拟同构，应用到所有移位便知 $\underline{\operatorname{Hom}}_R(P,-)$ 保拟同构。若 $Y$ 有界下方，可取有界下方逐项内射替代 $Y\to I$。对偶结论也表明 $\underline{\operatorname{Hom}}_R(-,I)$ 保拟同构。两种算法的比较由复形上的图给出。

$$
\underline{\operatorname{Hom}}_R(P,Y)
\longrightarrow\underline{\operatorname{Hom}}_R(P,I)
\longleftarrow\underline{\operatorname{Hom}}_R(X,I).
$$

第一个箭头逐分量与 $Y\to I$ 后复合，第二个逐分量与 $P\to X$ 前复合；两者均为拟同构。若比较两组替代，可以把代入 $P$ 的比较映射和代入 $I$ 的比较映射同普通 Hom 的前后复合交换。改变某个比较映射一个同伦时，对应的 Hom 映射也链同伦。具体地，若 $f-g=d_Yh+hd_X$，后复合诱导的同伦在 $\varphi$ 上取 $h\varphi$；前复合诱导的同伦在 $n$ 次 $\varphi$ 上取 $(-1)^n\varphi h$。代入内部 Hom 的微分，含 $\varphi$ 本身微分的两项抵消，留下 $(f-g)\varphi$ 或 $\varphi(f-g)$。因此这两条比较给出同一导出函子的自然计算。对集中在零次的模，正次数 $n$ 的上同调为 $\operatorname{Ext}^n_R(X,Y)$。

**定理 11.4（有界导出伴随）**　设 $X,Y$ 有界上方，$Z$ 有界下方，则自然同构

$$
\operatorname{Hom}_{D(R)}(X\otimes_R^{\mathbf L}Y,Z)
\cong
\operatorname{Hom}_{D(R)}(X,\mathbf R\underline{\operatorname{Hom}}_R(Y,Z)).
$$

**证明**　分别取 $X,Y$ 的有界上方投射替代 $P,Q$。$P\otimes_R Q$ 有界上方，每项投射，因为投射模是自由模的直和项，自由模的张量仍自由，投射模的直和投射。因此左侧由 $\underline{\operatorname{Hom}}_R(P\otimes_RQ,Z)$ 的零次同调计算。右侧用 $P$ 计算态射，用 $Q$ 计算导出内部 Hom，得到 $\underline{\operatorname{Hom}}_R(P,\underline{\operatorname{Hom}}_R(Q,Z))$ 的零次同调。命题 11.1 给出两者的自然同构。证毕。

## 11.4 换底与完美复形

设 $R\to S$ 为交换环态射。对 $X,Y$ 的有界上方投射替代 $P,Q$，$S\otimes_RP$ 与 $S\otimes_RQ$ 均逐项为投射 $S$-模，因为换底保持自由模和直和项。普通张量的结合与换底同构给出复形级的同构

$$
S\otimes_R(P\otimes_RQ)
\cong (S\otimes_RP)\otimes_S(S\otimes_RQ).
$$

两边分别计算 $S\otimes_R^{\mathbf L}(X\otimes_R^{\mathbf L}Y)$ 和 $(S\otimes_R^{\mathbf L}X)\otimes_S^{\mathbf L}(S\otimes_R^{\mathbf L}Y)$。这条公式可逐项用平衡关系核对，$s\otimes(p\otimes q)$ 送到 $(s\otimes p)\otimes(1\otimes q)$，逆映射乘起两个 $S$ 系数。

称导出对象为完美，若它可由有界的有限生成投射模复形表示。对素数 $p$，$\mathbb F_p[0]$ 在 $D(\mathbb Z)$ 中是完美的，自由模型为 $[\mathbb Z\xrightarrow{\times p}\mathbb Z]$，放在次数 $-1,0$。换底到 $\mathbb F_p$ 后得到

$$
\mathbb F_p\otimes_{\mathbb Z}^{\mathbf L}\mathbb F_p
\cong \mathbb F_p[1]\oplus\mathbb F_p[0].
$$

两个项上的微分为零，因此这个分解可在复形上直接看到。对同一完美对象取 $\mathbf R\underline{\operatorname{Hom}}_{\mathbb Z}(\mathbb F_p,\mathbb Z)$，模型在次数 $0,1$ 各有一份 $\mathbb Z$，微分为乘 $-p$。它的唯一非零上同调位于次数一，值为 $\mathbb F_p$。

## 11.5 由完美复形的对偶计算 Hom

**命题 11.5**　设 $P$ 为有界的有限生成投射模复形，写 $P^\vee=\underline{\operatorname{Hom}}_R(P,R[0])$。对复形 $Z$，有自然链同构

$$
P^\vee\otimes_R Z\longrightarrow\underline{\operatorname{Hom}}_R(P,Z),
\qquad
\varphi\otimes z\longmapsto\big(x\longmapsto(-1)^{(\deg z)(\deg x)}\varphi(x)z\big).
$$

**证明**　若 $L$ 为有限自由模，在一组基及其对偶基上可直接验证 $L^\vee\otimes_R M\to\operatorname{Hom}_R(L,M)$ 是同构。若 $L$ 是有限自由模的直和项，则包含和投影给出两边各自的同一分量，限制到它仍为同构。所以在上式的每个分量都可使用此公式。$P$ 只在有限多个次数非零，在固定总次数中出现的积就是有限直和，故所给映射在分次模层面为同构。

令 $\varphi$ 与 $z$ 的次数分别为 $a,b$。对次数 $-a$ 的 $x$，Hom 微分中含 $d_Zz$ 的项带符号 $(-1)^{ab}$。张量微分的对应项为 $(-1)^a\varphi\otimes d_Zz$，评价后的符号为 $(-1)^{a+a(b+1)}=(-1)^{ab}$。对次数 $-a-1$ 的 $x$，Hom 微分中含 $\varphi(d_Px)$ 的系数为 $-(-1)^{a+b+ab}$。张量端来自 $d\varphi=-(-1)^a\varphi d_P$ 的对应系数为 $-(-1)^{a+(a+1)b}$，二者相等。在其他次数两项均为零，故上式与微分交换。证毕。

$P^\vee$ 仍有界且逐项有限生成投射，故本命题也把 $\mathbf R\underline{\operatorname{Hom}}(P,Z)$ 写成 $P^\vee\otimes_R^{\mathbf L}Z$。例如令 $S=\mathbb F_p$，前一节中 $S$ 的对偶由 $\mathbb Z\xrightarrow{-p}\mathbb Z$ 放在次数 $0,1$ 得到。与 $S$ 张量后微分为零，所以 $\mathbf R\underline{\operatorname{Hom}}_{\mathbb Z}(S,S)$ 在次数 $0,1$ 各为 $S$。这个结果和 $S\otimes_{\mathbb Z}^{\mathbf L}S$ 的两个次数相差一次平移，可从两个两项模型直接核对。

## 11.6 导出 Hom 的换底

**命题 11.6**　设 $R\to S$ 为交换含幺环的同态，$X$ 为完美 $R$-复形，$Y\in D^-(R)$。则有自然同构

$$
S\otimes_R^{\mathbf L}\mathbf R\underline{\operatorname{Hom}}_R(X,Y)
\cong
\mathbf R\underline{\operatorname{Hom}}_S(S\otimes_R^{\mathbf L}X,S\otimes_R^{\mathbf L}Y).
$$

**证明**　取 $X$ 的有界有限生成投射模型 $P$，取 $Y$ 的有界上方投射模型 $Q$。因 $P$ 有界，在每个总次数中，$\underline{\operatorname{Hom}}_R(P,Q)$ 只含有限多个 $\operatorname{Hom}_R(P^i,Q^j)$。每个这样的模是有限个 $Q^j$ 的直和项，所以投射。若 $P^i=0$ 对 $i<a$ 且 $Q^j=0$ 对 $j>b$，则 Hom 复形在 $b-a$ 次以上也为零。因此左侧可以直接用 $S\otimes_R\underline{\operatorname{Hom}}_R(P,Q)$ 计算。

在复形上，定义换底映射为把 $s\otimes f$ 送到 $s'\otimes x\mapsto ss'\otimes f(x)$。它逐项尊重张量关系，并与第 11.1 节的 Hom 微分交换，因为 $S$ 集中在零次。若 $P^i$ 是有限自由模，换底后同一组基将此映射化为 $S\otimes_R(Q^j)^m\cong(S\otimes_RQ^j)^m$。对有限生成投射 $P^i$，利用它在有限自由模中的包含和投影限制到对应直和项，仍得同构。有限个分量可与张量交换，因此得到整个 Hom 复形的同构。右侧的 $S\otimes_RP$ 有界且逐项投射，$S\otimes_RQ$ 计算 $Y$ 的导出换底，所以它们的普通 Hom 复形正是右侧的一个模型。公式与链映射及链同伦相容，故给出所述自然同构。证毕。

有限性可以用一个次数为零的例子检验。取 $R=\mathbb Z$、$S=\mathbb Q$，$X=\bigoplus_{n\ge1}\mathbb Z$，$Y=\mathbb Z$。$X$ 自由，换底也正合，故这次的导出比较直接化为

$$
\mathbb Q\otimes_{\mathbb Z}\prod_{n\ge1}\mathbb Z\longrightarrow\prod_{n\ge1}\mathbb Q .
$$

其像恰是有共同分母的有理数列。任一张量元素只用有限多个有理系数，可为它们通分。反过来，有共同分母 $d$ 的数列可写成 $d^{-1}\otimes(a_n)$。例如不存在被所有 $2^n$ 整除的非零整数，故 $(2^{-n})_{n\ge1}$ 不在像中。这里 Hom 产生的无限积已经足以使换底映射失去满射性。

## 练习

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ha-derived-tensor-1">

**练习 11.1**　设 $R=k[t]$、$S=R/(t)$。算 $S\otimes_R^{\mathbf L}R/(t^m)$，其中 $m\ge1$。给出其每次上同调及普通换底保留的部分。

</div>

<div data-mb-exercise="ha-derived-tensor-2">

**练习 11.2**　若 $X$ 的有界有限生成投射模型为 $P$，写出对任意模 $M$ 的 $\mathbf R\underline{\operatorname{Hom}}_R(X,M[0])$ 的计算模型与可能非零的次数范围。再令 $M=R$，证明这个模型逐项为有限生成投射。

</div>

<div data-mb-exercise="ha-derived-tensor-3">

**练习 11.3**　设 $S=\mathbb Z/p$。用导出伴随检验 $\operatorname{Hom}_{D(\mathbb Z)}(S\otimes_{\mathbb Z}^{\mathbf L}S,\mathbb Z[2])$ 的值。可先使用本章算出的两个具体模型。

</div>
