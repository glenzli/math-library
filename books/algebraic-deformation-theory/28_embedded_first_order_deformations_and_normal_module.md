# 第二十八章　固定环境空间时，哪些方程能一起挪动

原点在平面里沿两个方向都能移动，但忘掉它在平面里的位置，每个移动过的单点仍是一个单点。区别在于此次要保留嵌入：允许改定义理想，却不允许用坐标变换把改动消掉。只把各条方程分别加上一个微小项也不够，它们原有的关系必须继续相容。我们先用双数上的平坦性辨认这项约束，再用一个长度三的非完全交例子说明为什么不能按生成元个数直接乘维数。

## 28.1　平坦性怎样保护特殊纤维

固定域 $k$、交换 $k$ 代数 $R$ 和理想 $I\subseteq R$，记 $B=R/I$。设 $D=k[\epsilon]/(\epsilon^2)$。在固定环境 $\operatorname{Spec}(R\otimes_kD)$ 中，**一阶嵌入形变**是理想 $J\subset R\otimes_kD$，使 $J$ 模 $\epsilon$ 的像为 $I$，且商模 $Q=(R\otimes_kD)/J$ 对 $D$ 平坦。环境与其坐标已固定，所以两个不同的理想就是不同的形变。

**引理 28.1（双数的平坦判据）。** 一个 $D$ 模 $M$ 平坦，当且仅当
$$
\ker(\epsilon:M\to M)=\epsilon M.
\tag{28.1}
$$

**证明。** 平坦时把包含 $(\epsilon)\hookrightarrow D$ 与 $M$ 张量，得到单射 $M/\epsilon M\to M$，就是乘 $\epsilon$。反过来，从 $M/\epsilon M$ 的一组 $k$ 基选提升 $m_i$。它们生成 $M$：任一元素先模 $\epsilon$ 表成有限个基的组合，余项是 $\epsilon m$；再对 $m$ 同样取模，二阶项为零。若存在有限关系 $\sum_i(a_i+\epsilon b_i)m_i=0$，其中 $a_i,b_i\in k$，模 $\epsilon$ 先得 $a_i=0$。式 (28.1) 接着给 $\sum_i b_i m_i\in\epsilon M$，再模 $\epsilon$ 得 $b_i=0$。所以这些提升构成自由基，$M$ 平坦。$\square$

应用引理可得一个有效的检查：若 $J$ 是嵌入形变，则
$$
\{g\in R:\epsilon g\in J\}=I.
\tag{28.2}
$$
一边由提升 $g\in I$ 到 $J$ 再乘 $\epsilon$ 得到；反过来，若 $\epsilon g$ 在 $J$ 中，$g$ 的商类被 $\epsilon$ 杀死，由平坦性它模 $\epsilon Q$ 已为零。若特殊纤维中有非零元素却这样被杀死，就没有得到平坦形变。

## 28.2　理想的提升就是一张线性图

**定理 28.2（嵌入切空间）。** 一阶嵌入形变与下列向量空间自然双射：
$$
\operatorname{Hom}_R(I,B)=\operatorname{Hom}_B(I/I^2,B).
\tag{28.3}
$$
当此形变函子由一个 Hilbert 概形代表时，式 (28.3) 就是其在 $[I]$ 的切空间。右边称为法模；$I/I^2$ 是余法模。

**证明。** 对 $f\in I$ 取一个提升 $f-\epsilon h\in J$，定义 $\phi(f)=h\bmod I$。若换一个提升，两者之差有形 $\epsilon(h'-h)\in J$，据式 (28.2)，$h'-h$ 落在 $I$。加法及乘 $R$ 元素保持提升关系，故 $\phi$ 是 $R$ 线性的。$I$ 对 $B$ 的作用为零，从而 $\phi(I^2)=0$。

反过来，对一个 $R$ 线性 $\phi:I\to B$，置
$$
J_\phi=\{f-\epsilon h:f\in I,\ h\bmod I=\phi(f)\}.
$$
这是理想：用 $r+\epsilon s$ 乘其中一项，结果是 $rf-\epsilon(rh-sf)$，而 $sf\in I$，故新线性项正是 $\phi(rf)$。模 $\epsilon$ 的像显然是 $I$。若 $r+\epsilon s$ 的商类被 $\epsilon$ 杀死，则 $\epsilon r\in J_\phi$，按定义 $r\in I$；从 $r+\epsilon s$ 减去 $r-\epsilon h\in J_\phi$，所得正是 $\epsilon(s+h)$。因此商满足式 (28.1)，确为平坦。最后，从 $J$ 读回的 $\phi$ 给的是原来的 $J$：一个提升的所有可能线性项只差 $I$ 中的元素，而 $\epsilon I\subset J$。两构造互逆。$\square$

如果 $f_1,\ldots,f_c$ 生成 $I$，就可以先给每个 $\phi(f_j)$ 赋值，再检验 $f_j$ 之间的全部 $R$ 线性关系。只要检验通过，$J_\phi$ 由 $f_j-\epsilon h_j$ 生成，其中 $h_j$ 是相应的任一提升。确实，可先用这些式子消去任意 $J_\phi$ 元素的常数项，余下属于 $\epsilon I$；而 $\epsilon I$ 已由同一批式子乘 $\epsilon$ 得到。

例如若 $f_1,\ldots,f_c$ 是正则序列，Koszul 复形的一阶正合性说明，生成元的关系由 $f_\ell f_j-f_j f_\ell=0$ 对应的向量生成。其系数都在 $I$，所以在 $B$ 中不限制 $\phi(f_j)$。也可直接看余法模：若 $\sum_j a_j f_j\in I^2$，先减去一个系数在 $I$ 中的表达式，把右边减成零；剩余的关系系数都在 $I$，所以 $a_j$ 本就全在 $I$。故 $I/I^2$ 以这 $c$ 个方程类为自由基。这里的正则序列条件是必要的计算输入，而不是任选生成元都能用的规则。

## 28.3　一个长度三的点为什么只有六个方向

在 $R=k[x,y]$ 中取 $I=(x^2,xy,y^2)$。商 $B$ 以 $1,x,y$ 的像为基，两个坐标的任意二次乘积都为零。理想的关系由
$$
y\cdot x^2-x\cdot xy=0,\qquad y\cdot xy-x\cdot y^2=0
$$
生成。要核实这一点，设 $f x^2+gxy+h y^2=0$。令 $x=0$ 得 $h=xh_1$，消去一个 $x$ 后令 $y=0$ 得 $f=yf_1$。再代回即有 $g=-xf_1-yh_1$；原关系正是所列两条的线性组合。

以 $u,v,w\in B$ 分别表示三个生成元的像，约束为 $yu=xv$、$yv=xw$。若 $u_0,v_0,w_0$ 是它们的常数项，两式就变成 $u_0y=v_0x$、$v_0y=w_0x$。因 $x,y$ 在 $B$ 中线性独立，三个常数项都为零，剩下各自的两个线性系数任取；切空间维数恰是 $6$。特别地，三条方程不能按每条任取三个系数来算成 $9$ 维。

若忘掉嵌入，环境坐标变换可能把某个方向变成平凡方向。比如 $\operatorname{id}+\epsilon\partial$ 是模 $\epsilon$ 为恒等的自同构，其中 $\partial:R\to R$ 是 $k$ 导子；它把 $I$ 送成一阶形变，对应 $\phi(f)=-\partial(f)\bmod I$。负号来自此处的 $f-\epsilon h$ 约定。这个方向在固定环境的 Hilbert 函子里通常不为零，不应被自动除掉。

## 28.4　从一个仿射图到法层

若把 $R$ 局部化，余法模限制与局部化交换，式 (28.2) 的理想提升和线性图描述也逐项局部化。对固定概形 $X$ 的闭子概形 $Z$，可以在仿射开上应用定理，再在交集用局部化核对。重合处的法模映射相同当且仅当提升的理想相同，故它们恰好能粘成理想层。这样，一阶嵌入形变就是从 $\mathcal I_Z/\mathcal I_Z^2$ 到 $\mathcal O_Z$ 的层同态，也就是法层的全局截面。这个推论不需要先证明 Hilbert 概形存在，也不从法层截面数断言高阶一定可提升。

经典法层公式见 [S. A. Strømme, *Elementary Introduction to Representable Functors and Hilbert Schemes*, Theorem 10.1](https://people.tamu.edu/~jml/strommeHilb.pdf#page=19)。下一章继续检查长度三的例子：六个一阶方向究竟是真的自由参数，还是只在一阶看起来自由？

## 习题

[查看本章题解](SOLUTIONS.md#第二十八章)

<div data-mb-exercise="ch28-ex01">

**练习 28.1。** 取 $R=k[x,y]$、$I=(x-a,y-b)$，其中 $a,b\in k$。把所有一阶嵌入形变写成理想，并说明为什么它们的商代数作为带标记的 $D$ 代数却都相同。

</div>

<div data-mb-exercise="ch28-ex02">

**练习 28.2。** 在平面取双直线 $I=(y^2)$，证明扰动 $(y^2-\epsilon x)$ 平坦，并证明它不可能由模 $\epsilon$ 为恒等的环境坐标变换从常值理想得到。允许任意特征。

</div>

<div data-mb-exercise="ch28-ex03">

**练习 28.3。** 设 $I=(x^d,y)$，$d\ge 1$。直接由两个生成元的关系证明嵌入切空间有维数 $2d$，并写出任给两个切参数所对应的平坦理想。

</div>

<div data-mb-exercise="ch28-ex04">

**练习 28.4。** 判断 $(x^2-\epsilon,xy,y^2)$ 与 $(x^2-\epsilon x,xy,y^2)$ 哪一个是 $(x^2,xy,y^2)$ 的平坦提升。对不平坦的一项，指出特殊纤维里被错误杀死的元素；对平坦的一项，给出自由基。

</div>

<div data-mb-exercise="ch28-ex05">

**练习 28.5。** 对长度三理想 $(x^2,xy,y^2)$，计算所有模 $\epsilon$ 为恒等的环境自同构在切空间内产生的子空间。说明即使在特征 $2$，它仍有维数 $2$，并给出将这些方向除掉后的向量空间维数。

</div>
