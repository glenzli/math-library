# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**解答 1.1。** 偶数集与奇数集互补，故恰有一个属于 $\mathcal U$。若偶数集大，则 $[(-1)^n]=1$，因为等于 $1$ 的指标恰为偶数。若奇数集大，同理 $[(-1)^n]=-1$。记这两种情形的标准值为 $c=1$ 或 $c=-1$，则

$$
\alpha=c+[1/n].
$$

由第一章的无穷小计算，$\alpha\approx_{\mathbb R}c$，故 $\operatorname{st}_{\mathbb R}(\alpha)=c$。又有 $[1/n]>0$，所以 $\alpha>c$，不等于其标准部分。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**解答 1.2。** 对每个 $n\ge1$，$0<n/(n+1)<1$，所以 $0<\beta<1$。由 $1-\beta=[1/(n+1)]$ 是无穷小，得 $\operatorname{st}_{\mathbb R}(\beta)=1$。各项都非零，因此取倒数可逐项计算，

$$
\beta^{-1}=[(n+1)/n]=1+[1/n],\qquad \beta^{-1}-1=[1/n].
$$

故 $\beta^{-1}$ 大于 $1$ 但与 $1$ 无穷接近，标准部分也是 $1$。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**解答 1.3。** $\xi$ 的代表序列普通收敛到 $(0,0)$，$\zeta$ 是该点的常序列，$\omega$ 的代表序列普通收敛到 $(0,1)$。由命题 1.5 与标准部分的唯一性，三者的标准部分依次为 $(0,0)$、$(0,0)$、$(0,1)$。$\xi$ 的第一坐标在每个指标都非零，和 $\zeta$ 的代表没有一个指标相同，因此两超点不同。

两段欧氏超距离按代表序列计算为

$$
{}^*d(\xi,\zeta)=[\sqrt 2/n],\qquad
{}^*d(\zeta,\omega)=[1+1/n].
$$

第一段为正无穷小，标准部分为 $0$。第二段等于 $1$ 加正无穷小，标准部分为 $1$，恰是两个不同标准部分点之间的欧氏距离。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**解答 1.4。** $\mathcal U_0$ 包含 $\mathbb N$，排除空集。取包含某个成员的更大集合，或取两个成员的交，仍包含 $n_0$。互补的两集合恰有一个包含 $n_0$，故 $\mathcal U_0$ 是超滤。它含单点集合 $\{n_0\}$，因此不是自由超滤。

依 $\mathcal U_0$ 的等价关系满足 $[x_n]=[y_n]$ 当且仅当 $x_{n_0}=y_{n_0}$。所以取第 $n_0$ 项良定义且单射，常序列保证它满射。超实数的同一取值映射把 $[d(x_n,y_n)]$ 送到 $d(x_{n_0},y_{n_0})$，故距离一致。每个超点实际上都等于第 $n_0$ 项的常序列类。即使 $X=\mathbb R$，每个超点也近标准，但开覆盖 $\{(-k,k):k\ge1\}$ 没有有限子覆盖。故用主超滤时，该条件不足以刻画紧致性。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**解答 1.5。** 若 $x_n\to x$，对每个 $\varepsilon>0$，使 $d_X(x_n,x)<\varepsilon$ 的指标集合余有限，所以它属于每个自由超滤，得所需的无穷接近。

若序列不收敛到 $x$，则有 $\varepsilon_0>0$ 使 $A=\{n:d_X(x_n,x)\ge\varepsilon_0\}$ 无限。令

$$
\mathcal F_A=\{B\subseteq\mathbb N:A\setminus B\text{ 有限}\}.
$$

它包含 $\mathbb N$，因为 $A$ 无限而排除空集。扩大 $B$ 只会缩小 $A\setminus B$，对两个成员取交时相应的补差是两个有限集的并。因此它为滤子，含 $A$ 和所有余有限集。由引理 1.2，$\mathcal F_A$ 延伸为自由超滤 $\mathcal V$。在 $\mathcal V$ 下，使 $d_X(x_n,x)<\varepsilon_0$ 的指标集是 $A$ 的补集，它不能和 $A$ 同时属于 $\mathcal V$。故这个超幂中的 $[x_n]$ 不在 $x$ 的单子中。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**解答 2.1。** 对 $\xi=[x_n]\in{}^*[a,b]$，在实数超幂中读同一代表序列，有 $a\le\xi\le b$，且 $|\xi|\le\max\{|a|,|b|\}$。由命题 1.6 得标准部分 $s\in\mathbb R$。若 $s<a$，则 $|\xi-s|\ge a-s>0$，违反无穷接近。若 $s>b$，同理有 $|\xi-s|\ge s-b>0$。故 $s\in[a,b]$，而实直线的距离与区间上的限制距离一致，所以 $\xi$ 在区间中近标准。由定理 2.4，$[a,b]$ 紧致，$a=b$ 时也成立。

若 $a<b$，取 $x_n=a+(b-a)/n$，它们都在 $(a,b]$，在 $\mathbb R$ 中收敛到 $a$。因此同一代表序列在实数超幂中的标准部分为 $a$。若在 $(a,b]$ 中还近标准于某个 $t$，则用相同距离在 $\mathbb R$ 中也近标准于 $t$，由唯一性得 $t=a$，但 $a$ 不属于该半开区间。故 $[x_n]$ 在 $(a,b]$ 中不近标准。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**解答 2.2。** 对 $k\in\mathbb N$，若 $[x_n]\in\mu_{\mathbb N}(k)$，则 $\{n:d(x_n,k)<1/2\}\in\mathcal U$。因距离值只有 $0$ 和 $1$，这个指标集就是 $\{n:x_n=k\}$，所以 $[x_n]=\iota_{\mathbb N}(k)$。常序列显然在自身的单子中，故单子是单元素集合 $\{\iota_{\mathbb N}(k)\}$。

对 $\xi=[n]$，使距离小于 $1/2$ 的指标集只有 $\{k\}$，对任意标准 $k$ 都不是大集。故 $\xi$ 不近标准，由定理 2.4 得空间不紧致。原空间的直径为 $1$，所以任意两超点的超距离也至多为 $1$。例如 $\xi$ 与任意标准点 $k$ 的超距离恰为 $1$，因为 $\mathbb N\setminus\{k\}\in\mathcal U$。这一有限距离上界不足以得到无穷接近。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**解答 2.3。** 对固定 $x\in(0,1]$，若 $y$ 在定义域内且 $|x-y|<x/2$，则 $y>x/2$，所以

$$
|1/y-1/x|=\frac{|y-x|}{xy}\le\frac{2}{x^2}|y-x|.
$$

这给出在 $x$ 的连续性。令 $\xi=[1/n]$，$\zeta=[1/(n+1)]$，两代表序列的距离 $1/(n(n+1))$ 普通趋于零，故 $\xi\approx_{(0,1]}\zeta$。像的代表序列分别为 $(n)$ 和 $(n+1)$，像的超距离等于标准数 $1$，故像不无穷接近。由定理 2.6，$f$ 不一致连续。

两代表序列在 $\mathbb R$ 中都收敛到 $0$，所以在实数超幂中的标准部分均为 $0$。若它们中的某一点在 $(0,1]$ 中近标准于 $a$，同样的距离会给出它在实数超幂中也近标准于 $a$。唯一性迫使 $a=0$，不在定义域中。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**解答 2.4。** 对 $a,b\ge0$，有 $\sqrt a+\sqrt b\ge|\sqrt a-\sqrt b|$，故

$$
|\sqrt a-\sqrt b|^2
\le|\sqrt a-\sqrt b|(\sqrt a+\sqrt b)
=|a-b|.
$$

给定 $\varepsilon>0$，令 $\delta=\varepsilon^2$。若 $|a-b|<\delta$，则 $|\sqrt a-\sqrt b|<\varepsilon$，故平方根一致连续。平方函数 $q(x)=x^2$ 本身处处连续，因为在固定 $x\ge0$ 处，对 $y\ge0$ 且 $|y-x|<1$ 有 $|q(y)-q(x)|\le(2x+1)|y-x|$。

对 $\xi=[n]$、$\zeta=[n+1/n]$，两点的超距离为 $[1/n]$，故无穷接近。平方后的逐项距离为

$$
(n+1/n)^2-n^2=2+1/n^2\ge2.
$$

所以像不无穷接近，且两输入超点本身都与任何标准点相距大于 $1$，因为代表序列趋于 $+\infty$。这与平方函数在每个标准点处连续相容。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**解答 2.5。** 记 $i:A\to K$ 为包含映射。对 $A$ 中的两个代表序列，在 $A$ 中逐项相等的指标与在 $K$ 中逐项相等的指标相同，所以 ${}^*i$ 为单射。因 $d_A(a,b)=d_K(i(a),i(b))$ 对每对 $a,b\in A$ 成立，逐项取超距离得到保距性。

对 $\xi\in{}^*A$，由 $K$ 紧致知 $k=\operatorname{st}_K({}^*i(\xi))$ 存在。若 $\xi$ 在 $A$ 中近标准于 $a$，则经包含映射后仍与 $\iota_K(a)$ 无穷接近，故 $k=a\in A$。反过来，若 $k\in A$，则 $\xi$ 到 $\iota_A(k)$ 的超距离等于 ${}^*i(\xi)$ 到 $\iota_K(k)$ 的超距离，后者为无穷小，故 $\xi$ 在 $A$ 中近标准。

若 $A$ 为真稠密子集，取 $k\in K\setminus A$。对每个 $n\ge1$，由稠密性可取 $a_n\in A\cap B_K(k,1/n)$。于是 $i(a_n)\to k$，由命题 1.5 知 $\xi=[a_n]$ 的像在 $K$ 中标准部分为 $k$。由于 $k\notin A$，前一结论表明 $\xi$ 在 $A$ 中不近标准。

</div>
