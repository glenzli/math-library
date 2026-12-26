# 第五十三章　行列式点过程中已知一些点的出现或缺失后，新核怎样由 Schur 补精确给出

上一章证明了任意有限半正定收缩核的行列式点过程存在唯一。本章进一步询问当我们只观察一部分基集合，或者已知一些点必在、必不在随机集合中时，剩余点的联合律如何改变。三种操作各有精确的矩阵表达：边缘化只截取主子矩阵，取补把核改为 $I-K$，条件化则由 Schur 补给出。这样一来，“选入一个点会不会降低其他点的入选概率”可以用具体的非负二次型回答，而不是仅由两点负相关猜测一般相关性。

## 53.1　基集合限制和补集

设有限基集合 $E$、Hermitian 核 $0\preceq K\preceq I$，$X$ 为其 DPP。对任意 $R\subseteq E$，考虑在 $R$ 上的边缘随机集合 $X\cap R$。任意 $S\subseteq R$ 有

$$
 \mathbb P(S\subseteq X\cap R)=\mathbb P(S\subseteq X)=\det K_{SS}.
$$

所以它恰是较小基集合 $R$ 上以 $K_{RR}$ 为核的 DPP。主子矩阵继承 $0\preceq K_{RR}\preceq I_R$，且包含概率唯一确定概率律。这是“只观察一部分点但没有附加条件”的结果。

**定理 53.1（补集的核）。** 随机补集 $Y=E\setminus X$ 的核为 $I-K$。

**证明。** 对 $S\subseteq E$，

$$
 \begin{aligned}
 \mathbb P(S\subseteq Y)
 &=\mathbb P(X\cap S=\varnothing)
   =\mathbb E\prod_{i\in S}(1-I_i)\\
 &=\sum_{T\subseteq S}(-1)^{|T|}\det K_{TT}
   =\det(I_S-K_{SS}) .
 \end{aligned}
 \tag{53.1}
$$

最后一步是主子式展开，将 $I_S-K_{SS}$ 的行分解为恒等行及负矩阵行。右端正是核 $I-K$ 的 $S$ 主子式，且 $I-K$ 为半正定收缩，故由包含概率定义及唯一性结论成立。证毕。

例如当 $K$ 是秩 $r$ 的投影时，$I-K$ 为秩 $n-r$ 的投影，补集大小确定为 $n-r$，吻合上一章的固定点数表示。公式 (53.1) 也给一个精确“空洞”概率 $\mathbb P(X\cap S=\varnothing)=\det(I_S-K_{SS})$。

## 53.2　条件已知一组点都出现时，剩余核减少

令 $A\subseteq E$、$R=E\setminus A$，并假设包含事件 $A\subseteq X$ 的概率严格正，即 $\det K_{AA}>0$。若 $A$ 为空，条件不改变概率律，以下块逆公式可按空块理解；以下证明非空 $A$ 时的实质情形。由于 $K_{AA}$ 半正定且行列式正，它严格正定、可逆。

**定理 53.2（条件包含的 Schur 核）。** 在事件 $A\subseteq X$ 条件下，剩余随机点集 $X\cap R$ 是以

$$
 K^{+A}=K_{RR}-K_{RA}K_{AA}^{-1}K_{AR}
 \tag{53.2}
$$

为核的 DPP。该核半正定并且满足 $K^{+A}\preceq K_{RR}\preceq I_R$。

**证明。** 对任意 $S\subseteq R$，由条件概率及包含式，

$$
 \mathbb P(S\subseteq X\cap R\mid A\subseteq X)
     =\frac{\det K_{A\cup S,A\cup S}}{\det K_{AA}}.
$$

把主子矩阵按 $A,S$ 排列（同时排列行列不改变行列式），对块矩阵以可逆 $K_{AA}$ 作 Schur 补，得到上述比值

$$
 \det\bigl(K_{SS}-K_{SA}K_{AA}^{-1}K_{AS}\bigr)
       =\det (K^{+A})_{SS}.
$$

这给正确的条件包含概率。说明核半正定：对任意 $v\in\mathbb C^{|R|}$，令 $u=-K_{AA}^{-1}K_{AR}v$，由 $K\succeq0$，

$$
 v^*K^{+A}v
    =\begin{pmatrix}u\\v\end{pmatrix}^*
       \begin{pmatrix}K_{AA}&K_{AR}\\K_{RA}&K_{RR}\end{pmatrix}
       \begin{pmatrix}u\\v\end{pmatrix}\ge0.
$$

又减掉的矩阵 $K_{RA}K_{AA}^{-1}K_{AR}=(K_{AA}^{-1/2}K_{AR})^*(K_{AA}^{-1/2}K_{AR})$ 半正定，故 $K^{+A}\preceq K_{RR}\preceq I_R$。因此它是合法 DPP 核，并由包含概率唯一性识别为该条件律。证毕。

特别对单个被条件选入的点 $a$，假设 $K_{aa}>0$，则对于任意其他 $i$，

$$
 \mathbb P(i\in X\mid a\in X)
                  =K_{ii}-\frac{|K_{ia}|^2}{K_{aa}} .
 \tag{53.3}
$$

右边不大于无条件概率 $K_{ii}$，且仅当 $K_{ia}=0$ 时相等。这直接体现一个点的出现如何改变另一个点的条件入选概率。定理53.2更强，因为它提供了整个剩余随机集合的联合包含结构，不只是单点的条件概率。

## 53.3　条件已知一组点都缺失时，剩余核增加

仍令 $A\subseteq E$、$R=E\setminus A$，这次给定事件 $A\cap X=\varnothing$，并假设其概率严格正。由 (53.1)，这等价于 $\det(I_A-K_{AA})>0$，故 $I_A-K_{AA}$ 正定可逆。

**定理 53.3（条件排除的 Schur 核）。** 在事件 $A\cap X=\varnothing$ 条件下，剩余集合 $X\cap R$ 是以

$$
 K^{-A}=K_{RR}+K_{RA}(I_A-K_{AA})^{-1}K_{AR}
 \tag{53.4}
$$

为核的 DPP，且 $0\preceq K_{RR}\preceq K^{-A}\preceq I_R$。

**证明。** 根据定理53.1，补集 $Y=E\setminus X$ 的核为 $H=I-K$。事件 $A\cap X=\varnothing$ 正是 $A\subseteq Y$。因此由定理53.2，在该条件下 $Y\cap R$ 的核为

$$
 H^{+A}=H_{RR}-H_{RA}H_{AA}^{-1}H_{AR}
     =I_R-K_{RR}-K_{RA}(I_A-K_{AA})^{-1}K_{AR}.
$$

注意非对角块 $H_{RA}=-K_{RA}$、$H_{AR}=-K_{AR}$，两个负号相消。再在基集合 $R$ 上取补，则 $X\cap R=R\setminus(Y\cap R)$ 的条件核是 $I_R-H^{+A}$，正是 (53.4)。因 $0\preceq H^{+A}\preceq I_R$，得到 $0\preceq K^{-A}\preceq I_R$；而新增项是半正定的平方型，所以 $K^{-A}\succeq K_{RR}$。证毕。

当 $A=\{a\}$ 且 $K_{aa}<1$，公式给

$$
 \mathbb P(i\in X\mid a\notin X)
             =K_{ii}+\frac{|K_{ia}|^2}{1-K_{aa}}
                         \quad(i\ne a).
 \tag{53.5}
$$

若 $0<K_{aa}<1$，(53.3) 与 (53.5) 可以用全概率公式核对：

$$
 \begin{aligned}
 &K_{aa}\left(K_{ii}-\frac{|K_{ia}|^2}{K_{aa}}\right)
 +(1-K_{aa})\left(K_{ii}+\frac{|K_{ia}|^2}{1-K_{aa}}\right)\\
 &=K_{ii}.
 \end{aligned}
$$

若 $K_{aa}=0$，包含事件概率为零，不得使用 (53.3) 的除法；若 $K_{aa}=1$，排除事件概率为零，不可使用 (53.5)。这些边界情形并不是条件公式失效的矛盾，而是零概率事件上的条件律并未由原随机集合唯一给出。

## 53.4　同时给定出现与缺失的有限数据

取互不相交的 $A,B\subseteq E$，假设混合条件事件

$$
 \mathcal E=\{A\subseteq X,\ B\cap X=\varnothing\}
             \quad\text{具有严格正概率}.
$$

先由定理53.2 条件包含 $A$，将核替换为定义在 $E\setminus A$ 上的 $K^{+A}$。剩下 $B$ 的排除条件在这一新概率律下仍有严格正概率，因为它是
$\mathbb P(\mathcal E)/\mathbb P(A\subseteq X)>0$。故可对新核应用 (53.4)，在 $E\setminus(A\cup B)$ 上获得混合条件的核。空的条件集合直接忽略相应一步即可。

这种方式不需要把一个非 Hermitian 的混合条件矩阵强行解释成某种新的核。每一步的矩阵始终是 Hermitian 半正定收缩，因而始终有合法的概率律。也可以反过来先排除 $B$、再包含 $A$，得到的条件概率律必相同，因为两者都对应同一个正概率事件（此处无需额外声称一般 DPP 核表示在不同相位选择下唯一）。

**例 53.4。** 取二点核

$$
 K=\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix},
$$

其本征值 $3/4,1/4$，是合法严格收缩核。第二个点无条件包含概率为 $1/2$；若第一个被选入，由 (53.3) 为 $1/2-(1/16)/(1/2)=3/8$；若第一个未被选入，由 (53.5) 为 $1/2+(1/16)/(1/2)=5/8$。两种条件事件概率均为一半，条件概率平均为 $1/2$。使用联合包含也可核对 $\mathbb P(1,2\in X)=\det K=3/16$，除以 $\mathbb P(1\in X)=1/2$ 正好得到 $3/8$。

**例 53.5。** 对 $n$ 点上的秩一投影核 $K=uu^*$（$\|u\|=1$），过程恰选一个点。若条件点 $a$ 满足 $|u_a|>0$，那么

$$
 K_{RR}=u_Ru_R^*,\qquad
 K_{Ra}K_{aa}^{-1}K_{aR}=u_Ru_R^*,
$$

故 $K^{+\{a\}}=0$，剩余点集必为空。如果排除 $a$ 且 $|u_a|^2<1$，(53.4) 给新核

$$
 K^{-\{a\}}=\frac{u_Ru_R^*}{1-|u_a|^2},
$$

这仍为秩一投影，因为 $\|u_R\|^2=1-|u_a|^2$，它正好对应剩余位置按原 $|u_i|^2$ 概率重新归一化后选一个点。

## 53.5　一个可直接检验的概率负相关结论

对任意不交集合 $A,S\subseteq E$，若 $\mathbb P(A\subseteq X)>0$，定理53.2 给 $0\preceq(K^{+A})_{SS}\preceq K_{SS}$。在半正定矩阵序下行列式单调：若 $0\preceq C\preceq D$，对 $\epsilon>0$ 有 $0\preceq(D+\epsilon I)^{-1/2}(C+\epsilon I)(D+\epsilon I)^{-1/2}\preceq I$，其行列式至多一，乘回给 $\det(C+\epsilon I)\le\det(D+\epsilon I)$，令 $\epsilon\downarrow0$ 得所需结论。

于是

$$
 \mathbb P(S\subseteq X\mid A\subseteq X)
          \le\det K_{SS}=\mathbb P(S\subseteq X).
$$

若 $\mathbb P(A\subseteq X)=0$，联合包含事件概率也为零。因此总有

$$
 \mathbb P(A\cup S\subseteq X)
              \le \mathbb P(A\subseteq X)\mathbb P(S\subseteq X)
                       \quad(A\cap S=\varnothing).
 \tag{53.6}
$$

这给任意两个不相交的“全部指定点均出现”事件的负相关，而不只限单点。它仍不是对任意两种增事件负关联性的证明；后者包含更一般的事件布尔组合，不能从此处的特定包含事件直接推广。我们保留这个精确的结论边界，而不把部分负相关自动升级为全部负相关。

**小结。** 限制基集合给主子矩阵，补集给 $I-K$，正概率包含或排除条件分别使剩余核按 Schur 补减少或增加。反复应用可精确处理混合条件；矩阵序进一步导出多点包含事件的负相关不等式。

## 习题

<div data-mb-exercise="ch53-ex01">

若核 $K=\operatorname{diag}(1/3,2/3,1/2)$，分别求只观察点 $1,3$ 的边缘核、补集核、以及给定点二出现后其余点上的条件核。

</div>

<div data-mb-exercise="ch53-ex02">

在例53.4 的二点核中，使用补集公式求 $\mathbb P(X=\varnothing)$，并从上一章的包含概率反演式独立核对该值。

</div>

<div data-mb-exercise="ch53-ex03">

取三点核

$$
 K=\begin{pmatrix}1/2&1/4&0\\1/4&1/2&1/4\\0&1/4&1/2\end{pmatrix}.
$$

其谱为 $1/2,1/2\pm\sqrt2/4$，均位于 $(0,1)$。给定点二被选入，求点一、三上的条件核和两点同时被选的条件概率。

</div>

<div data-mb-exercise="ch53-ex04">

对习题53.3 的同一个核，若给定点二未被选入，求剩余两点的条件核。比较其单点包含概率与原来的边缘概率。

</div>

<div data-mb-exercise="ch53-ex05">

若 $K=uu^*$，$u=(1/\sqrt3,1/\sqrt3,1/\sqrt3)^{\mathsf T}$，先给定点一未被选，再给定点二被选。求第一步剩余核、第二步剩余核，以及混合事件的概率。

</div>
