# 第八十六章：端点处的两个兼容条件，怎样变成普通的极限和余极限

一个二变量函子在两条输入边上可以沿不同的方向变化。若只取所有对角值，通常还不能得到我们需要的 end 或 coend：还需通过每个非恒等箭头传递两端之间的约束。上一章的扭箭范畴恰好把这些传递组织成一个普通图表，因此既可用极限统一收集兼容的读数，也可用余极限识别必须等价的代表。本章逐个核对两种普遍性质与箭头方向，最后在集合中计算自然变换族与张量型的商；这比单独记忆两个并不直观的等式更容易避免把逆变方向弄反。

前置：[扭箭范畴与边缘细分](85_twisted_arrow_categories_and_edgewise_subdivision.md)、[end 与 coend](11_ends_and_coends.md)。

## 86.1 从楔族恢复扭箭图上的锥

固定小范畴 $C$、范畴 $D$、函子 $F:C^{\mathrm{op}}\times C\to D$。对 $u:x'\to x$ 和 $v:y\to y'$，简写 $F(u,v):F(x,y)\to F(x',y')$，即省略第一分量的对偶记号。

对象 $T\in D$ 上的楔族是箭头 $p_x:T\to F(x,x)$（$x\in C$），满足对每支 $f:x\to y$ 有
$$
F(1_x,f)p_x=F(f,1_y)p_y:T\to F(x,y).
$$
end 是这种楔族的通用源：到它的唯一箭头等价于给出一个楔族。

令 $\pi:\operatorname{Tw}(C)\to C^{\mathrm{op}}\times C$ 为上一章投影。给定楔族，对每个扭箭对象 $f:x\to y$ 定义
$$
q_f=F(1_x,f)p_x=F(f,1_y)p_y .
$$
对扭箭态射 $(u,v):f\to g$，其中 $g=vfu$，我们检验锥的兼容条件：
$$
\begin{aligned}
F(u,v)q_f
 &=F(u,vf)p_x\\
 &=F(1_{x'},vf)F(u,1_x)p_x\\
 &=F(1_{x'},vfu)p_{x'}=q_g.
\end{aligned}
$$
中间用到了楔族在 $u$ 上的兼容性。各处对象类型保持一致，例如 $F(u,1_x)p_x$ 落在 $F(x',x)$。反过来若给定图表 $F\pi$ 上的锥 $q_f:T\to F(x,y)$，则取 $p_x=q_{1_x}$。扭箭范畴有从 $1_x$ 到 $f$ 的态射 $(1_x,f)$，也有从 $1_y$ 到 $f$ 的态射 $(f,1_y)$，由锥的兼容性得到上述楔条件，并迫使原来的 $q_f$ 正是由 $p$ 给出的公式。这两个对应完全互逆，并且在源 $T$ 上自然（预复合任意箭头，两边都只是逐分量预复合）。

**定理 86.1（end 是扭箭极限）。** 如果以下任一个对象存在，另一个也存在，并自然同构：
$$
\int_{x\in C} F(x,x)\ \cong\ \lim_{\operatorname{Tw}(C)}(F\pi).
$$

**证明。** 上面的锥与楔族的自然双射表明，代表这两种族的普遍对象代表同一函子；用各自通用族互相产生的箭头，由唯一性可见两个复合都是恒等。因此这同构不仅比较对象，也保持所有指定分量。$\square$

## 86.2 coend 必须同时逆转范畴和端点位置

coend 的余楔族是 $j_x:F(x,x)\to T$，并对每个 $f:x\to y$ 满足
$$
j_x F(f,1_x)=j_y F(1_y,f):F(y,x)\to T .
$$
注意这里的共同源是反向交叉项 $F(y,x)$，而不是 $F(x,y)$。定义投影 $\pi':\operatorname{Tw}(C)^{\mathrm{op}}\to C^{\mathrm{op}}\times C$，把 $f:x\to y$ 送到 $(y,x)$；若扭箭范畴中的原态射为 $(u,v):f\to g$，则反向态射 $g\to f$ 在新投影下给 $(v^{\mathrm{op}},u)$。这确实是基底中从 $(y',x')$ 到 $(y,x)$ 的箭头；投影的恒等与复合来自反转后交换因子的函子。

由余楔族定义余锥分量
$$
k_f=j_x F(f,1_x)=j_y F(1_y,f).
$$
若原扭箭态射为 $(u,v):f\to g$，则余锥条件是 $k_f F(v,u)=k_g$，其中 $k_f$ 定义域为 $F(y,x)$。直接计算：
$$
\begin{aligned}
k_f F(v,u)
 &= j_x F(vf,u)\\
 &= j_x F(1_x,u)F(vf,1_{x'})\\
 &= j_{x'} F(u,1_{x'})F(vf,1_{x'})\\
 &= j_{x'} F(vfu,1_{x'})=k_g .
\end{aligned}
$$
第三行使用余楔族在 $u:x'\to x$ 上的条件。反向从余锥取 $j_x=k_{1_x}$，通过上节的两支扭箭态射反向后的兼容条件恢复两端等式及所有原分量。这给关于目标 $T$ 自然的双射。

**定理 86.2（coend 是反向扭箭余极限）。** 两者存在性等价，并有保持分量的自然同构
$$
\int^{x\in C}F(x,x)\ \cong
\operatorname*{colim}_{\operatorname{Tw}(C)^{\mathrm{op}}}(F\pi').
$$

**证明。** 余楔族和余锥的自然双射已在上面证明。用代表这两类映射族的通用余锥相互产生箭头，唯一性保证两个复合均恒等。$\square$

普通范畴的这个构造可以参见 [Mac Lane 原著中 end 与扭箭的练习](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/maclanecat.pdf#page=232)。两套公式的相反方向不是符号上的装饰；如果只把 $\operatorname{Tw}(C)$ 换成它的对偶却不交换端点，通常连所需函子都没有正确的类型。

## 86.3 集合中的兼容族和商

例如给两个函子 $P,Q:C\to\mathbf{Set}$，取
$$
F(x,y)=\operatorname{Hom}_{\mathbf{Set}}(P(x),Q(y)).
$$
在集合中对一个点给楔族，恰是选择各映射 $p_x:P(x)\to Q(x)$，使 $Q(f)p_x=p_yP(f)$，这就是自然变换条件。故 end 的底层集合恰为 $\operatorname{Nat}(P,Q)$。

再取 $W:C^{\mathrm{op}}\to\mathbf{Set}$ 与 $P:C\to\mathbf{Set}$，令 $F(x,y)=W(x)\times P(y)$。coend 在集合中可显式写为
$$
\left(\coprod_{x\in C} W(x)\times P(x)\right)/\!\sim,
$$
其中最小等价关系由每个 $f:x\to y$、$w\in W(y)$、$p\in P(x)$ 的关系
$$
(W(f)w,p)_x\sim(w,P(f)p)_y
$$
生成。括号下标记录不交并中来自哪个对象。确实，映入任意集合的函数族降为商上的函数，恰当且仅当同意这些生成关系；它们正是余楔条件，故这份商满足 coend 的通用性质。

固定对象 $c\in C$，取 $W(x)=C(x,c)$。商中的类 $[w,p]_x$ 可送到 $P(w)p\in P(c)$。生成关系的两端在此映射下一致，因为 $P(wf)p=P(w)P(f)p$。反向把 $z\in P(c)$ 送到 $[1_c,z]_c$；前者复合后者立即是恒等，而每个 $[w,p]_x$ 由取箭头 $w:x\to c$ 的生成关系等于 $[1_c,P(w)p]_c$。故两者互逆，得到 co-Yoneda 的具体等式
$$
\int^{x\in C}C(x,c)\times P(x)\cong P(c).
$$
这里从两种代表到同一个元素的识别是显式的，而不是只比较集合基数。

## 习题

<div data-mb-exercise="ct-86-1">

**86.1** 设 $C=[1]$，唯一非恒等箭头为 $f:0\to1$。对于集合值二变量函子 $F$，用一张拉回图表示它的 end，写出两个共同目标映射。

</div>

<div data-mb-exercise="ct-86-2">

**86.2** 保持 $C=[1]$，把 coend 写成推出，指出共有源及两个映射，并说明为何不能使用上题的交叉项。

</div>

<div data-mb-exercise="ct-86-3">

**86.3** 对单对象群范畴，若函子 $P,Q$ 分别是两个集合上的左群作用，解释它们的自然变换集合为什么恰是群等变映射集合。

</div>

<div data-mb-exercise="ct-86-4">

**86.4** 取 $C=[1]$，$P(0)=\{a,b\},P(1)=\{c\}$，且 $P(f)$ 为常值映射；取固定权 $W(0)=W(1)=\{*\}$。计算 coend 的商类及基数。

</div>

<div data-mb-exercise="ct-86-5">

**86.5** 对任意小范畴和函子 $P:C\to\mathbf{Set}$，固定对象 $c$；用上文 co-Yoneda 的映射说明若 $w=vu$（$u:x\to y,v:y\to c$），则三类 $[w,p]_x,[v,P(u)p]_y,[1_c,P(w)p]_c$ 为同一个商类。

</div>
