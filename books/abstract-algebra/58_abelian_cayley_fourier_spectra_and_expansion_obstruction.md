# 第五十八章　有限阿贝尔群的 Cayley 谱与扩张障碍

有限群的 Cayley 图可以由一列群元素定义。对有限阿贝尔群，相应归一化邻接算子以群字符为特征向量。本章利用有限维环面上的抽屉原理构造一个特征值接近于一的非平凡字符，证明当有限阿贝尔群的阶趋于无穷时，固定长度的平移序列不能产生统一正谱隙。

## 58.1 有限阿贝尔群的字符与正交性

设 $G$ 是有限阿贝尔群，采用加法记号，$N=|G|$。其复字符是群同态
$$
 \chi:G\longrightarrow \mathbb C^\times.
$$
有限性保证每个 $\chi(x)$ 都是单位根，因而可以看成单位圆上的元素。字符全体 $\widehat G$ 在逐点乘法下组成有限阿贝尔群。记函数空间的归一化内积为
$$
 \langle f,h\rangle=\frac1N\sum_{x\in G}f(x)\overline{h(x)} .
$$
若 $\chi,\psi$ 不同，则 $\eta=\chi\overline\psi$ 是非平凡字符。选一个 $g$ 使 $\eta(g)\ne1$，平移变量得
$$
 \sum_{x\in G}\eta(x)=\sum_{x\in G}\eta(x+g)
                    =\eta(g)\sum_{x\in G}\eta(x),
$$
从而该和为零。若 $\chi=\psi$，则 $\chi\overline\psi$ 是常数一，内积为一。由此所有字符正交归一。

为证明这些字符构成一组基，利用有限阿贝尔群的结构定理，写
$$
 G\simeq\mathbb Z/m_1\mathbb Z\oplus\cdots\oplus\mathbb Z/m_r\mathbb Z,
$$
其中各 $m_i\ge2$（平凡群允许空直积）。每个循环因子的字符由生成元的像确定，共有 $m_i$ 个可能的单位根；直积的字符由各个因子的限制决定，反之各因子上的字符乘积确定直积上的字符。因此 $|\widehat G|=\prod_i m_i=N$，与函数空间维数相同，群字符构成正交归一基。特别地，对每个函数 $f$，
$$
 f=\sum_{\chi\in\widehat G}\widehat f(\chi)\chi,\qquad
 \widehat f(\chi)=\langle f,\chi\rangle,\qquad
 \|f\|_2^2=\sum_\chi|\widehat f(\chi)|^2 .
$$
这就是有限阿贝尔群 Fourier 展开与 Parseval 恒等式。对 $\mathbb Z/m\mathbb Z$，基向量就是 $\chi_k(x)=\exp(2\pi ikx/m)$，其中指标 $k$ 模 $m$。

## 58.2 Cayley 平移算子的谱

选取一个非空序列 $s_1,\ldots,s_d\in G$，允许重复元素与零元素，并要求该多重集在取负后不改变各元素重数。定义一步平均平移算子
$$
 (Mf)(x)=\frac1d\sum_{j=1}^d f(x+s_j).
 \tag{58.1}
$$
这就是相应 Cayley 端口图的归一化邻接算子。为明确自环与重边约定，给平移序列选择对合 $j\mapsto\bar j$，使 $s_{\bar j}=-s_j$；若 $s_j=-s_j$，可取 $\bar j=j$。端口 $(x,j)$ 与 $(x+s_j,\bar j)$ 对应；恒等平移允许成为固定端口。邻接平均计数的是每个顶点的 $d$ 个端口，而不是简化后的不同邻点数或按自环贡献二而重新计数的普通图度数。矩阵元素非负，行和与列和均为一；由对称条件 $M=M^\ast$，并且作为平移酉算子的平均有 $\|M\|_{\mathrm{op}}\le1$。

对每个字符，
$$
 (M\chi)(x)=\chi(x)\frac1d\sum_{j=1}^d\chi(s_j).
$$
于是全部特征值为
$$
 \boxed{\theta_\chi=\frac1d\sum_{j=1}^d\chi(s_j),\qquad
 \chi\in\widehat G .}
 \tag{58.2}
$$
因为取负后重数对称，虚部在求和中相互抵消，特征值是实数。非平凡字符构成常数正交补的完整基，故中心化谱范数为
$$
 \lambda(G,S)=\max_{\chi\ne1}|\theta_\chi|,
$$
其中平凡群的常数正交补为零空间，规定限制算子范数为零。若平移序列生成的子群 $K$ 真包含于 $G$，则 Cayley 图的连通分支为 $K$ 的陪集；非平凡有限阿贝尔群 $G/K$ 存在非平凡字符，沿商映射拉回即得在 $K$ 上恒为一的非平凡字符。由式 (58.2) 它对应特征值一，故中心化谱范数等于一。即使 $K=G$，下述估计也表明不能保证统一的正谱隙。

例如取 $G=\mathbb Z/m\mathbb Z$（$m\ge3$），平移序列 $s_1=1,s_2=-1$。则
$$
 \theta_{\chi_k}=\frac12(e^{2\pi ik/m}+e^{-2\pi ik/m})
 =\cos(2\pi k/m).
$$
这是圈图的归一邻接谱。非平凡字符 $\chi_1$ 的特征值趋近于一，说明固定平移序列长度为二而令群阶趋于无穷不能给出统一的正谱隙；若 $m$ 为偶数，还存在特征值 $-1$，使绝对谱范数恒为一。

## 58.3 有限维环面上的抽屉原理

**定理（阿贝尔 Cayley 谱障碍）。** 对任意整数 $Q\ge2$，只要 $N>Q^d$，就存在一个非平凡字符 $\eta$，使
$$
 \theta_\eta\ge1-\frac{2\pi^2}{Q^2}.
 \tag{58.3}
$$
特别地，若 $d$ 固定且 $N$ 趋于无穷，则可选取一列非平凡特征值使其趋于一。

**证明。** 对各字符取唯一的角度坐标 $t_j(\chi)\in[0,1)$，使
$$
 \chi(s_j)=e^{2\pi i t_j(\chi)},\qquad j=1,\ldots,d .
$$
于是 $N$ 个字符分别给出 $d$ 维半开立方体 $[0,1)^d$ 中的 $N$ 个带字符标记的点（不同字符可以对应同一点）。将每个坐标轴区间分成 $Q$ 个同长半开区间，得到 $Q^d$ 个子立方体。因 $N>Q^d$，有两个不同字符 $\chi,\psi$ 的点属于同一个子立方体。于是对每个 $j$，$|t_j(\chi)-t_j(\psi)|<1/Q$。

![二维角坐标中的同格字符](assets/ch58-character-pigeonhole.svg)

图58.1　取 $G=\mathbb Z/10\mathbb Z$，平移序列为 $1,-1$，$Q=3$。十个字符的角坐标落入九个半开小方格，其中 $\chi_1,\chi_2$ 位于同一小格；其比值字符为非平凡字符 $\chi_9$。

令 $\eta=\chi\overline\psi$，它是非平凡字符，而且
$$
 \eta(s_j)=e^{2\pi i(t_j(\chi)-t_j(\psi))}.
$$
对任何实数 $u$，由 $1-\cos u=2\sin^2(u/2)\le u^2/2$ 得 $\cos u\ge1-u^2/2$。所以
$$
 \operatorname{Re}\eta(s_j)\ge1-\frac{2\pi^2}{Q^2}.
$$
由于 $\theta_\eta$ 是实数，对全部 $j$ 取平均便得到 (58.3)。证毕。

选取 $Q=\lfloor (N-1)^{1/d}\rfloor$（在 $N$ 足够大时 $Q\ge2$），则 $Q^d\le N-1<N$，从而定量地有
$$
 \lambda(G,S)\ge1-\frac{2\pi^2}
                    {\lfloor (N-1)^{1/d}\rfloor^2}.
 \tag{58.4}
$$
固定 $d$ 时分母趋于无穷，右侧趋于一；而归一谱范数不超过一，故谱范数趋于一。这个结论不需要生成元有任何给定的算术形式，也不取决于具体的有限阿贝尔群分解；证明仅利用字符数等于顶点数及每个字符在有限组生成元上的单位圆值。

## 58.4 统一谱隙的度数下界

称一列这样的 Cayley 图具有统一的正谱隙，如果存在某个固定 $\delta>0$ 使所有非平凡特征值绝对值不超过 $1-\delta$。由式 (58.3)，若取一个固定整数 $Q$ 使 $2\pi^2/Q^2<\delta$，则 $N>Q^d$ 会给出一个非平凡特征值大于 $1-\delta$，产生矛盾。因此必有
$$
 N\le Q^d,\qquad d\ge\frac{\log N}{\log Q}.
$$
也就是说，为了在越来越大的有限阿贝尔群中保证统一正谱隙，生成元列表的长度至少按群阶的对数增长。同样，如果只要求第二大代数特征值不超过 $1-\delta$，由于所构造的非平凡特征值接近正一而非负一，障碍依然存在。因此仅加入恒等平移消除周期性，不足以消除这种阿贝尔群的谱障碍。

上述限制并不排除非阿贝尔 Cayley 图或其他规则图的固定度数扩张构造。作为另一方向的具体例子，在 $G=(\mathbb Z/2\mathbb Z)^r$ 中独立均匀抽取 $d$ 个平移量（允许重复），则对任一非平凡字符 $\chi$，随机变量 $\chi(s_j)$ 独立且等概率取值 $\pm1$。对 $t>0$，利用 $\mathbb E e^{t\chi(s_j)}=\cosh t\le e^{t^2/2}$（逐项比较幂级数即可证明），指数 Markov 不等式给 $\Pr(\theta_\chi\ge\varepsilon)\le e^{-d\varepsilon^2/2}$（取 $t=\varepsilon>0$）；对负尾同理。再对 $N-1$ 个非平凡字符取并集界，得到 $\Pr(\lambda(G,S)\ge\varepsilon)\le2(N-1)e^{-d\varepsilon^2/2}$。当 $0<\varepsilon<1$ 且 $d>2\varepsilon^{-2}\log(2N)$ 时，右侧小于一，因此存在满足 $\lambda<\varepsilon$ 的序列。这里的随机选择仅用于证明存在性；固定 $\varepsilon$ 时，$d$ 取群阶对数数量级足够。

## 习题

<div data-mb-exercise="ch58-ex01">

列出 $G=\mathbb Z/5\mathbb Z$ 的全部字符，并确定它们在平移平均算子 $(Mf)(x)=(f(x+1)+f(x-1))/2$ 下的特征值。写出其中心化谱范数。

</div>

<div data-mb-exercise="ch58-ex02">

设 $G=(\mathbb Z/2\mathbb Z)^3$，平移序列由三个标准基向量组成。求全部归一 Cayley 特征值，并按重数列出。说明绝对谱范数为一的原因。

</div>

<div data-mb-exercise="ch58-ex03">

考虑 $G=\mathbb Z/8\mathbb Z$，平移序列为 $2,-2,0$。给出一个非平凡字符，其特征值恰为一，并据此说明图不连通。

</div>

<div data-mb-exercise="ch58-ex04">

若有限阿贝尔群阶为 $10001$，平移序列长度 $d=2$，取 $Q=100$，验证抽屉原理的适用条件并给出非平凡特征值的定量下界。

</div>

<div data-mb-exercise="ch58-ex05">

若要求任意规模的阿贝尔 Cayley 图的第二大代数特征值不超过 $0.9$，取 $Q=16$ 证明生成元列表长度必须至少为 $\log N/\log16$。说明是否需要把所有负特征值也限制在 $-0.9$ 以上。

</div>
