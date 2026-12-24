# 第六十三章　Bredon 同调的超 Tor 谱序列

上一章利用固定链的投射性与逆变系数的内射分解，建立了作用于整个轨道系数系统范畴的超 Ext 谱序列。协变同调方向的对应工具应使用平衡张量及协变系数的投射分解，从而让轨道范畴中的 Tor 控制固定同调系统到 Bredon 同调的转换。本章先证明左右可表系数的平坦性与左右分解的 Tor 计算相容，再从第一象限双链复形构造谱序列。最后给出诱导系数和投射维数至多一时的消失结果，并区别普通固定空间泛系数公式和一般轨道系数的导出张量。

## 63.1　协变可表系数与平坦性

记 $\mathcal B_G$ 为协变轨道系数系统范畴，其核、余核同样逐对象计算。对对象 $G/H$ 定义
$$
L_H(o)=\mathbb Z[\operatorname{Hom}_{\mathcal O_G}(G/H,o)].
\tag{63.1}
$$
箭头作用按后复合给出，这就是 $J_H(\mathbb Z)$。

**命题 63.1（协变可表投射及左右平坦性）。** 协变可表系数 $L_H$ 为 $\mathcal B_G$ 的投射对象，任意协变系数系统有来自此类对象的直和的满射。逆变可表系统 $R_K$ 在右变量平衡张量下正合，协变可表系统 $L_H$ 在左变量平衡张量下正合。

**证明。** 对协变 $N$，自然变换 $L_H\to N$ 由恒等箭头在对象 $G/H$ 处的取值 $n$ 唯一决定；在任一对象 $o$ 中，第 $u:G/H\to o$ 个基元取 $N(u)n$。故 $\operatorname{Nat}(L_H,N)\cong N(G/H)$，与命题 52.1 相同的元素提升和直和论证给投射性与足够投射对象。命题 56.2 给
$$
R_K\otimes_{\mathcal O_G}N\cong N(G/K);
$$
逐对象取值正合，因此左可表 $R_K$ 的右变量张量函子正合。命题 57.1 取 $A=\mathbb Z$ 给
$$
U\otimes_{\mathcal O_G}L_H\cong U(G/H),
$$
右可表 $L_H$ 的左变量张量也正合。平衡张量保持两侧直和，因为生成元、关系均在各直和项分别处理，所以可表直和在相应变量也正合。一般投射对象是可表直和的直和因子（提升其自身恒等映射使某满射分裂），故相应张量仍正合。证毕。

这种张量正合性称为平坦性。它来源于轨道范畴可表对象的取值公式，不应由每个对象的阿贝尔群自由性直接推断。

## 63.2　轨道范畴的 Tor

对逆变系数 $U$ 与协变系数 $N$，取协变投射分解 $Q_*\to N$，定义
$$
\operatorname{Tor}^{\mathcal O_G}_p(U,N)
=H_p(U\otimes_{\mathcal O_G}Q_*).
\tag{63.2}
$$
协变投射分解比较定理的证明与定理 52.2 完全同型（只用投射对象和逐对象正合）。因此任何两个覆盖同一映射的提升链同伦，取平衡张量后仍链同伦，故所得同调不依赖分解并对系数自然。

**命题 63.2（平衡的 Tor）。** 若改用逆变投射分解 $P_*\to U$，则
$$
\operatorname{Tor}^{\mathcal O_G}_p(U,N)
\cong H_p(P_*\otimes_{\mathcal O_G}N).
\tag{63.3}
$$
特别地零次 Tor 为普通平衡张量。

**证明。** 取双投射分解，构造第一象限双链群 $D_{p,q}=P_q\otimes_{\mathcal O_G}Q_p$，总边界取 $\partial_v+(-1)^p\partial_h$，其中 $\partial_v$ 降低 $p$，$\partial_h$ 降低 $q$。二者交换，且符号在垂直降一级时反转，所以总边界平方为零。第一象限过滤在每个总次数有限，故用双链复形过滤谱序列的标准收敛定理，两种先后计算次序都通向同一总同调。
先取垂直同调，由 $P_q$ 的平坦性，只有 $p=0$ 留下 $P_q\otimes_{\mathcal O_G}N$；取水平同调即 (63.3) 右侧。反过来，$Q_p$ 平坦，先取水平同调只在 $q=0$ 留下 $U\otimes_{\mathcal O_G}Q_p$，再求垂直同调就是 (63.2)。两种过滤皆仅一条非零线，故得到同构。零次计算为普通平衡张量，因为平衡张量在任一变量右正合：它由普通张量和对平衡关系取商构成，也可由其对双线性平衡映射的普适性验证保持余核。正合分解的零次余核遂为普通平衡张量。证毕。

## 63.3　固定同调系数的超 Tor 谱序列

仍取有限无反转 $G$-复形 $X$，记 $\mathcal H_q=H_q(\underline C_*(X))$ 为完整的逆变固定同调系数系统。

**定理 63.3（Bredon 同调泛系数谱序列）。** 对协变系数系统 $N$ 存在第一象限同调谱序列
$$
E^2_{p,q}=
\operatorname{Tor}^{\mathcal O_G}_p(\mathcal H_q,N)
\quad\Longrightarrow\quad H_{p+q}^G(X;N),
\tag{63.4}
$$
高页微分为
$$
d_r:E^r_{p,q}\longrightarrow E^r_{p-r,q+r-1}\qquad(r\ge2).
\tag{63.5}
$$

**证明。** 取协变投射分解 $Q_*\to N$，双链群
$$
D_{p,q}=\underline C_q(X)\otimes_{\mathcal O_G}Q_p.
$$
按命题 63.2 使用总边界 $\partial_v+(-1)^p\partial_h$；第一象限且固定链次数有界，故总次数上的过滤有限。先计算垂直同调，因为 $\underline C_q(X)$ 是逆变可表直和，命题 63.1 给平坦性，故 $p>0$ 消失、$p=0$ 留下 $\underline C_q(X)\otimes_{\mathcal O_G}N$。再求水平同调即 Bredon 同调，故总同调确为所求。
另一方面，每个 $Q_p$ 平坦，故 $-\otimes_{\mathcal O_G}Q_p$ 是正合函子，保持固定链复形的核、像和对应商群。因此先取水平同调得到
$$
H_q(\underline C_*(X)\otimes_{\mathcal O_G}Q_p)
\cong\mathcal H_q\otimes_{\mathcal O_G}Q_p.
$$
再取垂直同调即 (63.4) 的第二页。按 $p$ 过滤的同调谱序列中，第 $r$ 页使第一坐标降低 $r$，总次数降低一，故微分为 (63.5)。其极限页给总群的有限 *递增* 关联分次
$$
F_pH_n^G/F_{p-1}H_n^G\cong E^\infty_{p,n-p}.
$$
先前另一过滤已识别此总群为 Bredon 同调，证明完成。证毕。

这一 Tor 谱序列与上一章的 Ext 谱序列不是逐页简单对偶：它的微分方向、关联分次的过滤方向以及系数变元均不同。

## 63.4　消失条件与计算

**推论 63.4（平坦系数与诱导系数）。** 若 $N$ 为协变投射对象，或更一般在相关 $\mathcal H_q$ 上所有正次 Tor 消失，则
$$
H_q^G(X;N)\cong \mathcal H_q\otimes_{\mathcal O_G}N.
\tag{63.6}
$$
特别地若 $A$ 为自由阿贝尔群，$N=J_H(A)$，则
$$
H_q^G(X;J_H(A))\cong H_q(X^H;\mathbb Z)\otimes A.
\tag{63.7}
$$

**证明。** 在此假设下 (63.4) 只有 $p=0$ 列可能非零，任意高页微分的目标或来源均在零列外，故谱序列退化，且每个总次数只有一个关联分次，得到 (63.6)。若 $A$ 自由，$J_H(A)$ 为若干个 $L_H$ 的直和，协变投射，故满足条件。用命题 57.1 及 (62.2) 计算 (63.6) 的右侧即为 (63.7)。证毕。

若 $A$ 不是自由群，不能直接声称 $J_H(A)$ 投射。实际上 $J_H$ 将普通阿贝尔群的自由分解逐对象变成协变投射分解，因为每个轨道箭头集合有限，取其下标的直和保持正合；两个平衡张量公式可将此分解降到固定同调。

**推论 63.5（诱导系数 Tor 的普通计算）。** 对任意阿贝尔群 $A$，有
$$
\operatorname{Tor}^{\mathcal O_G}_p(U,J_H(A))
\cong \operatorname{Tor}_p^{\mathbb Z}(U(G/H),A).
\tag{63.8}
$$

**证明。** 取普通自由分解 $F_*\to A$（整数环上可取长度至多一，因为自由阿贝尔群的子群仍自由）。逐对象应用 $J_H$，即按箭头集取自由直和，保持正合性，并将自由群 $F_p$ 送为 $L_H$ 的直和投射对象。故 $J_H(F_*)$ 为 $J_H(A)$ 的协变投射分解。代入 (63.2)，命题 57.1 给 $U\otimes_{\mathcal O_G}J_H(F_p)\cong U(G/H)\otimes F_p$ 且与边界相容。取同调即为 (63.8)。证毕。

对诱导系数，谱序列 (63.4) 因普通 Tor 只在 $p=0,1$ 可能非零而退化，给出第五十七章的同调泛系数短正合列；其可分裂性则另由普通固定链自由分解论证得到。

**推论 63.6（两列短正合）。** 若在所有相关 $\mathcal H_q$ 上，$p\ge2$ 的 Tor 均消失，则
$$
0\to\mathcal H_n\otimes_{\mathcal O_G}N
\to H_n^G(X;N)
\to\operatorname{Tor}^{\mathcal O_G}_1(\mathcal H_{n-1},N)\to0.
\tag{63.9}
$$

**证明。** 第一象限谱序列仅有 $p=0,1$ 两列，故任何 $r\ge2$ 微分降第一坐标至少二，来源或目标为零，$E^\infty=E^2$。总次数 $n$ 对应的递增过滤只有 $F_0$ 和 $F_1$，前者即 $E^\infty_{0,n}$，后者与前者之商为 $E^\infty_{1,n-1}$，给 (63.9)。过滤本身并未提供自然或非自然的分裂，所以不把更强的结论加到这一一般情形中。证毕。

## 习题

<div data-mb-exercise="ch63-ex01" data-mb-answer="ch63-ex01-answer">

**习题 63.1。** 证明协变可表 $L_H$ 与任意逆变系数的平衡张量在第一变量中正合；解释为何这意味着其所有正次 Tor 为零。

</div>

<div data-mb-exercise="ch63-ex02" data-mb-answer="ch63-ex02-answer">

**习题 63.2。** 在 (63.4) 中，若 $E^2_{2,0}$ 与 $E^2_{0,1}$ 都非零，写出二页微分可能的方向。

</div>

<div data-mb-exercise="ch63-ex03" data-mb-answer="ch63-ex03-answer">

**习题 63.3。** 令 $U(G/H)=\mathbb Z/6$，求 $\operatorname{Tor}^{\mathcal O_G}_p(U,J_H(\mathbb Z/4))$ 各次群。

</div>

<div data-mb-exercise="ch63-ex04" data-mb-answer="ch63-ex04-answer">

**习题 63.4。** 若固定同调系数系统 $\mathcal H_q$ 只在 $q=0$ 非零，证明相应 Bredon 同调等于 $\operatorname{Tor}^{\mathcal O_G}_n(\mathcal H_0,N)$。

</div>

<div data-mb-exercise="ch63-ex05" data-mb-answer="ch63-ex05-answer">

**习题 63.5。** 取 $N=J_H(A)$，若 $X^H$ 的整数同调 $H_1=\mathbb Z/2$、$H_2=0$，且 $A=\mathbb Z/2$，使用超 Tor 第二页计算二次 Bredon 同调。

</div>

[查看本章题解](SOLUTIONS.md#第六十三章)
