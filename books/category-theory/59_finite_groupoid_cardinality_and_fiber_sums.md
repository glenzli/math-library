# 第五十九章：有限群胚怎样数出分数

一个置换把两种着色互换，但也可能固定另外两种。若只数等价类，这两类对称性留下的信息一样少；若直接数原来的对象，又会把改变标签造成的重复当成不同结构。本章给每个同构类乘上自同构群阶的倒数，从群作用的计数推导这里的权重，并说明为什么对一个函子按纤维求和时，不能只保留严格等于目标对象的那些箭头。

## 59.1 从带标签的对象数到带权的同构类

固定 Grothendieck 宇宙 $\mathcal U$。一个群胚是所有态射都可逆的范畴。下文所说有限群胚是 $\mathcal U$-小群胚，每个自同构群有限，同构类集合 $\pi_0(\mathcal G)$ 也有限；并不要求对象集合本身有限。记 $\operatorname{Aut}_{\mathcal G}(x)$ 为对象 $x$ 在群胚 $\mathcal G$ 中的自同构群。

**定义 59.1.** 有限群胚 $\mathcal G$ 的群胚基数（groupoid cardinality）是以下非负有理数。

$$
|\mathcal G|_{\mathrm h}=\sum_{[x]\in\pi_0(\mathcal G)}\frac{1}{|\operatorname{Aut}_{\mathcal G}(x)|}.
\tag{59.1}
$$

更换某个类的代表对象，只会通过共轭同构更换自同构群。群胚等价在同构类上给双射、在自同构群上给同构，故保持 (59.1)。不交并把两组求和项接在一起；积群胚的同构类是两类对象的有序对，自同构群是两群的积，因此群胚基数分别相加、相乘。一个有限集合视为离散群胚时，各自同构群平凡，(59.1) 退为普通对象数。单对象群胚 $BG$ 的自同构群为 $G$，所以其群胚基数是 $1/|G|$，而不是一。

**命题 59.2.** 有限群 $G$ 作用在有限集合 $S$ 上，定义作用群胚 $S/\!/G$ 的对象为 $S$，箭头 $s\to t$ 是满足 $gs=t$ 的群元素 $g$。其群胚基数是 $|S|/|G|$。

**证明.** 同构类是轨道，自同构群是稳定子。轨道 $O$ 中一类对象的贡献为 $1/|\operatorname{Stab}_G(s)|=|O|/|G|$，因为群到轨道的映射 $g\mapsto gs$ 的每个纤维都是稳定子的陪集。对轨道求和，分子相加得 $|S|$，分母始终为 $|G|$。

例如让 $\mathfrak S_2$ 交换两个位置，对二色有序着色列出的三种轨道是两种纯色和一种混色。纯色各有阶二稳定子，混色稳定子平凡，三项的总和为 $1/2+1/2+1=2$；与从四个带标签着色除以二得到的答案相同。若只看轨道集合，就会得到三。

## 59.2 纤维对象还要记录到目标的那个同构

**定义 59.3.** 对有限群胚的函子 $F:\mathcal X\to\mathcal Y$ 和目标对象 $y$，同伦纤维（homotopy fiber）$\mathcal X_y$ 的对象为 $(x,\alpha)$，其中 $\alpha:F(x)\xrightarrow{\sim}y$。箭头 $(x,\alpha)\to(x',\alpha')$ 是 $\mathcal X$ 中满足 $\alpha'\circ F(u)=\alpha$ 的箭头 $u:x\to x'$。复合继承自源群胚，因此这仍是群胚。

**定理 59.4（有限群胚的纤维求和）.** 同伦纤维有限，且有

$$
|\mathcal X|_{\mathrm h}
=\sum_{[y]\in\pi_0(\mathcal Y)}
  \frac{|\mathcal X_y|_{\mathrm h}}{|\operatorname{Aut}_{\mathcal Y}(y)|}.
\tag{59.2}
$$

**证明.** 固定 $y$；纤维每个部分由一个源同构类 $[x]$ 指定，只有 $[F(x)]=[y]$ 的类才出现。在这个部分固定代表对象 $x$，保留第一坐标恰为 $x$ 的全部纤维对象，便得到一个全子群胚。每个 $(x',\alpha')$ 与其中对象同构：选 $u:x'\xrightarrow{\sim}x$，把目标同构改为 $\alpha'\circ F(u)^{-1}$，即得所需纤维箭头。因此该全子群胚与该部分等价。它是集合 $\operatorname{Iso}_{\mathcal Y}(F(x),y)$ 受群 $\operatorname{Aut}_{\mathcal X}(x)$ 作用的群胚，元素 $v$ 将 $\alpha$ 送至 $\alpha\circ F(v)^{-1}$。选一个到 $y$ 的同构以后，$\operatorname{Iso}_{\mathcal Y}(F(x),y)$ 和 $\operatorname{Aut}_{\mathcal Y}(y)$ 双射，故由命题 59.2，该部分贡献 $|\operatorname{Aut}_{\mathcal Y}(y)|/|\operatorname{Aut}_{\mathcal X}(x)|$。每个群和集合均有限，且部分数有限，所以整个纤维有限。

将上式除以 $|\operatorname{Aut}_{\mathcal Y}(y)|$，再在目标的类和其下各源类中求和。每个源类恰出现一次，留下的项是 (59.1) 的权重，故得 (59.2)。

**例 59.5.** 设 $h:H\to G$ 是一个群同态。对 $Bh:BH\to BG$ 取其唯一目标对象的同伦纤维，得到集合 $G$ 受 $H$ 通过 $g\mapsto gh(v)^{-1}$ 作用的群胚。其群胚基数是 $|G|/|H|$，每个分量的自同构群是 $\ker h$。尤其 $*\to BC_2$ 的同伦纤维是具有两个对象的离散群胚，而严格纤维只有一个对象：在同伦纤维里，原本只有一个源对象，却出现两个不同的目标同构。

纤维中的目标同构不是额外的命名习惯；正是这份数据补回了目标自同构群的因子。下一章使用相同的计数把两个群胚之间的跨度变成线性算子。群胚基数与这种线性化的背景可对照 [Baez、Hoffnung、Walker，Higher-Dimensional Algebra VII: Groupoidification](https://www.tac.mta.ca/tac/volumes/24/18/24-18abs.html)。

## 练习

[查看本章答案](SOLUTIONS.md#第五十九章)

<div data-mb-exercise="ct-59-1">

**练习 59.1.** 令 $C_2$ 在集合 $\{1,2,3,4\}$ 上交换一与二，固定三与四。逐轨道计算群胚基数，并与轨道数比较。

</div>

<div data-mb-exercise="ct-59-2">

**练习 59.2.** 取同态 $h:C_6\to C_4$，将生成元送到 $2\pmod4$。确定 $Bh$ 的同伦纤维有几个分量、各自同构群，以及纤维求和给出的源群胚基数。

</div>

<div data-mb-exercise="ct-59-3">

**练习 59.3.** 把 $BC_2\amalg *\amalg BC_3$ 送到 $BC_2\amalg BC_3$：第一个和最后一个分量用恒等；中间点分量送进第一个目标分量。算两个目标纤维的基数，并检查 (59.2)。

</div>

<div data-mb-exercise="ct-59-4">

**练习 59.4.** 三格各涂 $a$ 或 $b$，$\mathfrak S_3$ 置换格子。按颜色的重复次数列出稳定子，算群胚基数；再说明把三格换成 $n$ 格时，为什么各项可以用二项式定理求和。

</div>

<div data-mb-exercise="ct-59-5">

**练习 59.5.** 设 $\mathcal Y$ 是在对象 $\{0,1\}$ 上任意有序对之间恰有一个箭头的群胚。考虑 $F:*\to\mathcal Y$ 将唯一对象送到 $0$。比较在 $1$ 处的严格和同伦纤维，并解释这和 $F:*\to\mathcal Y$ 是等价有何关系。

</div>
