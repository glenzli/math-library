# 第五十九章　Bredon Mayer–Vietoris 序列与等变悬挂

相对 Bredon 群及不变子复形切除允许只关注新增轨道胞腔。当一个空间由两个较易理解的不变子复形组成时，更直接的整体计算工具是 Mayer–Vietoris 序列：同时使用两部分的链与交集的链。我们将这个序列从逐次分裂的自然固定链序列中推导出来，明确交集包含和限制的两个相反符号，并用等变悬挂的上下两个锥解释任意系数系统下的次数提升。与普通悬挂类似，高次群有直接的移次同构，但零次、一次涉及两个固定锥点的系数；这些低次项必须保留而不能机械地全部移次。

## 59.1　不变子复形并的短正合列

设 $G$ 有限，$X=A\cup B$ 为有限无反转 $G$-复形中的不变子复形并，记 $W=A\cap B$。令 $i_A,i_B$ 分别为交集的包含，$j_A,j_B$ 为两部分到整个空间的包含。考虑自然固定链同态
$$
\underline C_*(W)\xrightarrow{I}
\underline C_*(A)\oplus\underline C_*(B)\xrightarrow{J}\underline C_*(X),
$$
$$
I(c)=(i_Ac,-i_Bc),\qquad J(a,b)=j_Aa+j_Bb.
\tag{59.1}
$$

**命题 59.1（固定链的并序列）。** 以下序列是自然链复形短正合，且逐次在系数系统范畴中分裂：
$$
0\to\underline C_*(W)\xrightarrow{I}
\underline C_*(A)\oplus\underline C_*(B)
\xrightarrow{J}\underline C_*(X)\to0.
\tag{59.2}
$$

**证明。** 对任意子群固定空间中的定向单纯形，若只在一部分中，则中间链群的该基元经 $J$ 一一对应整体链群基元；若在交中，则中间有两个同名基元，其和映到整体的一份，差是 $I$ 的像。因此逐对象短正合。要得到自然逐次分裂，可以按整个空间中的单纯形群轨道处理：只属于一部分的轨道送回那一部分；交集的轨道任选送回 $A$ 分量（所有轨道上一致采用该选择）。群平移不会改变这三类归属，因而选择与每个轨道限制映射相容，得到在每次数的自然右逆。包含与边界交换，故 (59.2) 是链复形层面的短正合。证毕。

这个逐次自然分裂不用假定任何系数系统具有平坦性或内射性，故可直接施以平衡张量或自然变换。

## 59.2　Mayer–Vietoris 连接同态

**定理 59.2（Bredon Mayer–Vietoris 序列）。** 在命题 59.1 的条件下，对任意协变系数 $N$ 与逆变系数 $M$ 有自然长正合列
$$
\cdots\to H_n^G(W;N)\to H_n^G(A;N)\oplus H_n^G(B;N)
\to H_n^G(X;N)\xrightarrow{\Delta}H_{n-1}^G(W;N)\to\cdots,
\tag{59.3}
$$
$$
\cdots\to H_G^n(X;M)\to H_G^n(A;M)\oplus H_G^n(B;M)
\xrightarrow{i_A^*-i_B^*}H_G^n(W;M)
\xrightarrow{\Delta^*}H_G^{n+1}(X;M)\to\cdots.
\tag{59.4}
$$

**证明。** 因 (59.2) 逐次自然分裂，取平衡张量给同方向的短正合链复形序列，取自然变换给反方向的短正合上链序列。第五十八章连接同态的证明仅用短正合列的提升、边界平方为零以及换提升的相容性，因此对这里同样适用。具体地，对 $X$ 中闭链 $z$，选择 $a,b$ 使 $J(a,b)=z$；有 $J(\partial a,\partial b)=0$，故存在唯一交集链 $w$ 满足
$$
(\partial a,\partial b)=(i_Aw,-i_Bw).
\tag{59.5}
$$
于是 $\Delta[z]=[w]$。若换一组提升，则差为交集链经 $I$ 的像，故 $w$ 差一个交集边界；若 $z$ 改一个边界，提升它的上一级链便同样得结论。
对交集的闭上链 $\varphi$，先取两部分上链 $(\alpha,\beta)$ 使 $i_A^*\alpha-i_B^*\beta=\varphi$。其微分在交集差为零，故是从 $X$ 限制出的唯一上链；该上链的类给 $\Delta^*[\varphi]$。良定义和各接点的正合性与定理 58.3 的短正合提升论证相同：连接类为零意味着能改变提升使其本身闭，其他接点通过纳入像与边界的提升等式核对。由原自然链短正合的符号约定，(59.3) 的第一映射为包含的一正一负，(59.4) 的中间映射为两限制之差。证毕。

## 59.3　等变悬挂的高次移位

设 $X$ 非空有限无反转 $G$-复形，加入两个全群固定的锥顶 $p_+,p_-$，定义无约化悬挂复形
$$
\Sigma X=C_+X\cup C_-X,
\qquad
C_\pm X=X*\{p_\pm\}.
\tag{59.6}
$$
两个锥的交为 $X$。群作用逐点固定两个锥顶，故整个新复形仍无反转。每个锥通过沿锥线到顶点的直线同伦等变收缩到自身顶点：在锥单纯形内增加顶点权重、同比例减小其余权重即可构造。

**定理 59.3（悬挂的正次移位）。** 对任意逆变系数系统 $M$，以及协变系数系统 $N$，当 $n\ge1$ 时，
$$
H_G^{n+1}(\Sigma X;M)\cong H_G^n(X;M),\qquad
H_{n+1}^G(\Sigma X;N)\cong H_n^G(X;N).
\tag{59.7}
$$

**证明。** 两个锥都等变同伦于一个全群固定点。由定理 53.5、56.6，其正次上同调和同调全为零，零次分别为 $M(G/G)$、$N(G/G)$。对正次数 $n\ge1$ 的部分，(59.4) 在左右为零的相邻两项之间使连接同态
$$
H_G^n(X;M)\to H_G^{n+1}(\Sigma X;M)
$$
为同构；(59.3) 同样使 $H_{n+1}^G(\Sigma X;N)\to H_n^G(X;N)$ 为同构。证毕。

低次正合列应单独保留：
$$
0\to H_G^0(\Sigma X;M)\to M(G/G)^2
\xrightarrow{r_+-r_-}H_G^0(X;M)
\to H_G^1(\Sigma X;M)\to0,
\tag{59.8}
$$
$$
0\to H_1^G(\Sigma X;N)\to H_0^G(X;N)
\xrightarrow{(p_*,-p_*)}N(G/G)^2
\to H_0^G(\Sigma X;N)\to0.
\tag{59.9}
$$
这里 $r_\pm$ 是从相应锥零次上同调限制到 $X$ 的映射，两者经固定锥点收缩识别后同为常映射 $p:X\to G/G$ 所诱导的 $p^*$；同调中的两个箭头亦由 $p_*$ 给出。这两个式子直接来自 Mayer–Vietoris 的低次部分，不能仅凭两个锥可缩就把中间的固定点系数删掉。

## 59.4　自由轨道悬挂的计算

令 $G$ 为有限群，$X=G/H$ 是离散轨道。定义悬挂 $\Sigma(G/H)$，其几何空间为两个固定锥点之间的 $|G/H|$ 条折线（每条中间顶点为原轨道点）。给逆变系数 $M$，令
$$
\rho:M(G/G)\to M(G/H)
$$
为唯一轨道箭头 $G/H\to G/G$ 的限制。由零维轨道胞腔公式，$H_G^0(G/H;M)=M(G/H)$，其他次数为零。故 (59.8) 的中间映射为 $(a,b)\mapsto\rho(a)-\rho(b)$，得到
$$
H_G^0(\Sigma(G/H);M)=
\{(a,b):\rho(a)=\rho(b)\},\qquad
H_G^1(\Sigma(G/H);M)\cong\operatorname{coker}\rho,
\tag{59.10}
$$
更高次均零。若系数 $N$ 协变，对应的唯一箭头给 $\theta:N(G/H)\to N(G/G)$，则
$$
H_1^G(\Sigma(G/H);N)=\ker\theta,\qquad
H_0^G(\Sigma(G/H);N)\cong N(G/G)^2/\{(\theta z,-\theta z):z\in N(G/H)\}.
\tag{59.11}
$$
当 $G=C_2,H=\{1\}$ 时，几何空间就是反射圆周（有两个固定锥点和交换的弧）。因此本公式推广了第二十、五十六章的反射圆周计算，并从两个锥的交集导出相同结果。

## 习题

<div data-mb-exercise="ch59-ex01" data-mb-answer="ch59-ex01-answer">

**习题 59.1。** 在 (59.1) 中验证 $JI=0$，并解释为何 $I$ 不能简单地取两个正包含而仍保持 $J$ 的正和不变。

</div>

<div data-mb-exercise="ch59-ex02" data-mb-answer="ch59-ex02-answer">

**习题 59.2。** 对 Mayer–Vietoris 同调连接同态，若闭链提升 $(a,b)$ 改为 $(a+i_Ac,b-i_Bc)$，证明由 (59.5) 得出的交集链 $w$ 只改变一个边界。

</div>

<div data-mb-exercise="ch59-ex03" data-mb-answer="ch59-ex03-answer">

**习题 59.3。** 若 $X$ 是带平凡作用的非空有限复形，取常值整数逆变系数。假设 $X$ 有 $k$ 个连通分支，利用 (59.8) 求悬挂的零、一次 Bredon 上同调。

</div>

<div data-mb-exercise="ch59-ex04" data-mb-answer="ch59-ex04-answer">

**习题 59.4。** 在轨道悬挂计算 (59.10) 中，若 $M(G/G)=M(G/H)=\mathbb Z$、$\rho$ 为乘三，求各次上同调。

</div>

<div data-mb-exercise="ch59-ex05" data-mb-answer="ch59-ex05-answer">

**习题 59.5。** 若 $H_G^n(X;M)$ 在所有 $n\ge1$ 中只在 $n=2$ 为 $\mathbb Z/5$，计算 $\Sigma^2X$ 的所有次数 $q\ge3$ 的 Bredon 上同调；为什么不能仅凭此给出低于三次的完整结果？

</div>

[查看本章题解](SOLUTIONS.md#第五十九章)
