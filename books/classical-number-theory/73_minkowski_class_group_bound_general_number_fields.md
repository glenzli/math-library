# 第七十三章　一般数域的 Minkowski 类数界：从加权凸体体积到有限理想类

在虚二次域中，理想能够直接画成复平面上的格。利用面积，我们已经获得了该类数域的理想类代表上界。一般数域的实嵌入和复嵌入同时存在，正确的凸体必须给复坐标赋予两重权重，并使所有嵌入绝对值的乘积能够以算术平均控制。本章精确计算这种凸体的体积，得到任意数域的 Minkowski 理想类界。这既证明理想类群总是有限群，也给出了在具体数域中确定类群生成元的一项有限化方法。

## 73.1 理想类群与理想的格体积

设数域 $K$ 次数 $N$，实嵌入数为 $r_1$、非实复共轭对数为 $r_2$，所以 $N=r_1+2r_2$。记整数环为 $A$，判别式为 $D_K$。这里使用整数环为 Dedekind 环的基本理想理论：任一非零分式理想可逆，非零整理想有唯一素理想分解，理想范数可乘。理想类群定义为
$$
 \operatorname{Cl}(K)=
  \{\text{非零分式理想}\}/\{\text{非零主分式理想}\}.
$$
一个类中的代表可以乘一个非零整数使其成为整理想，因为任何分式理想定义上都有一个公共分母。两个分式理想属于同一类恰当它们相差一个非零域元素生成的主分式理想。类群的阶（若有限）称为类数，记为 $h_K$。

对非零整理想 $\mathfrak a\subseteq A$，令
$$
 \mathcal N(\mathfrak a)=[A:\mathfrak a]=|A/\mathfrak a|.
$$
由于 $\mathfrak a$ 包含某个非零主理想 $(\alpha)$，且主理想的指数为 $|\operatorname{Norm}(\alpha)|$，故 $\mathfrak a$ 在 $A$ 中具有有限正指数，是秩为 $N$ 的自由整数模。经过第七十一章的 Minkowski 嵌入 $\iota$，$\iota(\mathfrak a)$ 成为 $\mathbb R^N$ 中 $\iota(A)$ 的有限指数子格。两个格之间的指数恰等于协体积之比（取子格的基本域，可由有限个原格基本域重排而成），因此
$$
 \boxed{\operatorname{covol}(\iota(\mathfrak a))
 =2^{-r_2}\sqrt{|D_K|}\,\mathcal N(\mathfrak a).}
 \tag{73.1}
$$

## 73.2 加权凸体的精确体积

对 $T>0$，在 Minkowski 空间 $\mathbb R^{r_1}\times\mathbb C^{r_2}$ 中定义
$$
 B_T=\left\{(x,z):
     \sum_{i=1}^{r_1}|x_i|+2\sum_{j=1}^{r_2}|z_j|\le T\right\}.
 \tag{73.2}
$$
它是一个中心对称的紧凸体。复坐标的权重二来自其在数域范数中出现两次，选择这种权重将使后面的算术平均具有准确的次数 $N$。

我们计算 (73.2) 的标准欧氏体积。令 $u_i=|x_i|\ge0$，每个实坐标的体积元在正负两边合并后为 $2\,du_i$；令 $v_j=2|z_j|\ge0$，在复平面中以极坐标积分角度，若 $|z_j|=r$，面积元为 $2\pi r\,dr=(\pi/2)v_j\,dv_j$。于是
$$
 \operatorname{vol}(B_T)
 =2^{r_1}\left(\frac\pi2\right)^{r_2}
  \int_{\substack{u_i,v_j\ge0\\\sum_i u_i+\sum_jv_j\le T}}
         \prod_{j=1}^{r_2}v_j\,du\,dv.
$$
其中单纯形积分恰为 $T^N/N!$。可将每个 $v_j$ 替换为一对非负变量 $a_j,b_j$ 之和：对任意只依赖其和的函数 $f$，
$$
 \int_{a,b\ge0,\ a+b\le S}f(a+b)\,da\,db
 =\int_0^S v f(v)\,dv
$$
（变换 $v=a+b$、$a$ 的取值为 $0\le a\le v$）。对所有 $r_2$ 个 $v_j$ 重复这一变换，原来带权积分便变成 $N=r_1+2r_2$ 个非负变量之和不超过 $T$ 的标准单纯形体积。该体积由逐次积分（或由标准单位单纯形体积并缩放）为 $T^N/N!$。于是得到
$$
 \boxed{\operatorname{vol}(B_T)
 =2^{r_1}\left(\frac\pi2\right)^{r_2}\frac{T^N}{N!}.}
 \tag{73.3}
$$

此处若使用复坐标模长的无权重总和，体积仍可计算，但它所对应的范数算术平均不再是最适当的次数权重；(73.2) 将这两个步骤的常数完全配合起来。

## 73.3 Minkowski 代表元界

**定理。** 每个理想类都至少有一个非零整理想代表 $\mathfrak b$ 满足
$$
 \boxed{\mathcal N(\mathfrak b)\le
     M_K:=\left(\frac4\pi\right)^{r_2}
       \frac{N!}{N^N}\sqrt{|D_K|}.}
 \tag{73.4}
$$

**证明。** 任取一个非零整理想 $\mathfrak a$。若选取 $T$ 使 (73.3) 的体积大于 $2^N$ 倍 (73.1) 的格协体积，则 Minkowski 凸体定理保证存在非零 $\alpha\in\mathfrak a$，使得 $\iota(\alpha)\in B_T$。将二者代入并整理，
$$
 2^{r_1}(\pi/2)^{r_2}\frac{T^N}{N!}
  >2^N 2^{-r_2}\sqrt{|D_K|}\mathcal N(\mathfrak a)
 \quad\Longleftrightarrow\quad
 T^N>\left(\frac4\pi\right)^{r_2} N!\sqrt{|D_K|}
                      \mathcal N(\mathfrak a).
$$
设 $T_0$ 为使后一式取等号的正数。可以将严格条件变为 $T=T_0$ 的非严格结论：取 $T_k\downarrow T_0$ 且 $T_k>T_0$，分别选取非零格点 $\alpha_k$；它们均位于固定紧凸体 $B_{T_1}$ 中，只能有有限多个格点，因此至少有一个非零格点在子列中重复无穷多次。该格点属于闭凸体 $B_{T_0}$。于是可以选择 $\alpha\ne0$ 满足
$$
 \sum_{\sigma\text{实}}|\sigma(\alpha)|
       +2\sum_{\tau\text{复代表}}|\tau(\alpha)|\le T_0 .
$$
将每个复嵌入绝对值重复列出两次，共有 $N$ 个正数。由算术平均不小于几何平均，
$$
 |\operatorname{Norm}(\alpha)|
 \le (T_0/N)^N
 =M_K\mathcal N(\mathfrak a).
 \tag{73.5}
$$

因为 $\alpha\in\mathfrak a$，有 $(\alpha)\subseteq\mathfrak a$；又 $\mathfrak a$ 可逆，所以
$$
 \mathfrak b=(\alpha)\mathfrak a^{-1}\subseteq A
$$
为非零整理想，其理想类为 $[\mathfrak a]^{-1}$，且由范数可乘，
$$
 \mathcal N(\mathfrak b)
  =|\operatorname{Norm}(\alpha)|/\mathcal N(\mathfrak a)
  \le M_K .
$$
由于任意理想类的逆类都有整理想代表 $\mathfrak a$，这个结果恰说明任意指定的理想类有满足 (73.4) 的代表。证毕。

这条不等式是一个实际的整数上界：若 $M_K$ 不是整数，可以直接将其取下整，因为整理想范数总为正整数。

## 73.4 类群有限性与有限素理想生成元

**推论一。** 数域的理想类群有限。

**证明。** 第七十二章已证明任何给定指数上界内只有有限多个整理想。结合 (73.4)，每个理想类都由这一有限列表中的至少一个理想代表，所以类群有限。证毕。

**推论二。** 类群由范数不超过 $M_K$ 的素理想的类生成。

**证明。** 任取一个理想类并选取满足界限的整理想 $\mathfrak b$。将其唯一分解为若干非零素理想的非负整数次幂。因为各非零素理想范数至少为二，且范数可乘，所以其中每个出现的素理想的范数都不超过 $\mathcal N(\mathfrak b)\le M_K$。在理想类群中，$[\mathfrak b]$ 就是这些素理想类的乘积。证毕。

所以当我们已知特定数域的素理想分解时，判断主理想性只需针对有限个素理想生成元及其关系，不必探索任意大的理想格。特别若 $M_K<2$，每个类都具有范数一的理想代表；范数一的整理想只能是 $A$ 自身。因此类数为一（整数环是主理想整环）。

## 73.5 例子及界限的尺度

对实二次域，$N=2,r_2=0$，公式变为
$$
 M_K=\frac12\sqrt{|D_K|}.
$$
例如 $K=\mathbb Q(\sqrt5)$，判别式五，$M_K=\sqrt5/2<2$，所以类数一。

对虚二次域，$N=2,r_2=1$，公式变为
$$
 M_K=\frac2\pi\sqrt{|D_K|}.
$$
这正是第二十五章从复平面理想格独立证明的二维界。取 $K=\mathbb Q(\sqrt{-5})$，$D_K=-20$，得 $2<M_K<3$，故每个理想类由范数一或二的整理想代表。二在该域分歧，唯一上方素理想 $\mathfrak p=(2,1+\sqrt{-5})$ 满足 $\mathfrak p^2=(2)$、范数二。因此类群由 $[\mathfrak p]$ 生成，其阶至多二。它非主理想，因为若 $\mathfrak p=(a+b\sqrt{-5})$，则 $a,b$ 为整数、$a^2+5b^2=2$，无解。故该域类数恰为二。

对完全实四次域 $K=\mathbb Q(\zeta_{15}+\zeta_{15}^{-1})$，第六十四章已证明其判别式为 $1125$，所以
$$
 M_K=\frac{4!}{4^4}\sqrt{1125}=\frac3{32}\sqrt{1125},
 \qquad 3<M_K<4 .
$$
因此只需考虑范数二、三的素理想来生成理想类群。第六十六章已计算二在该域保持素理想且剩余次数四（范数十六），三的唯一上方素理想剩余次数二（范数九），因此两者均没有范数二或三的素理想。故每个类的代表只能为范数一，类数一。这个例子展示了 Minkowski 类数界与圆分素理想分解如何联合确定有限类群。

## 习题

<div data-mb-exercise="ch73-ex01">

从 (73.3) 求完全实三次域和具有一个实嵌入、一对复嵌入的三次域的凸体体积，并分别写出其 Minkowski 类数界。

</div>

<div data-mb-exercise="ch73-ex02">

对 $K=\mathbb Q(i)$，计算 Minkowski 类数界，并据此证明类数一。

</div>

<div data-mb-exercise="ch73-ex03">

设一个数域的 Minkowski 类数界为 $M_K<5$。证明其类群由范数为二、三、四的素理想类生成；说明范数四对应的剩余次数与有理素数。

</div>

<div data-mb-exercise="ch73-ex04">

取 $K=\mathbb Q(\sqrt{-6})$，其判别式为负二十四。证明只需范数二、三的素理想类便可生成类群，并利用主理想 $(\sqrt{-6})$ 说明二者的类互逆。进一步求类数。

</div>

<div data-mb-exercise="ch73-ex05">

证明对任意整理想 $\mathfrak a$，$B_T$ 的非零格点 $\alpha\in\mathfrak a$ 对应整理想 $(\alpha)\mathfrak a^{-1}$，其范数至多 $T^N/(N^N\mathcal N(\mathfrak a))$，并说明其理想类。

</div>
