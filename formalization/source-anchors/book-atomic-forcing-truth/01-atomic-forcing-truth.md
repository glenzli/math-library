# #h-2fd99ddb008e15b3 原子迫使与真实集合语义

定理 #h-29d14ebc01852606（原子真值引理）：给定带实际条件的良基名称表示及名称秩，子名称秩严格下降；按名称秩取被条件选中的所有子名称值所成的实际集合。按排序后的两个名称秩的字典序递归定义原子迫使：
$$
\begin{aligned}
p\Vdash\tau\in\sigma
&\iff \forall t\le p\ \exists q\le t\ \exists (\rho,r)\in\sigma\,
(q\le r\land q\Vdash\tau=\rho),\\
p\Vdash\tau\subseteq\sigma
&\iff \forall(\rho,r)\in\tau\ \forall q\le p,r\ \exists s\le q\ (s\Vdash\rho\in\sigma),\\
p\Vdash\tau=\sigma
&\iff p\Vdash\tau\subseteq\sigma\land p\Vdash\sigma\subseteq\tau.
\end{aligned}
$$
设 $G$ 为实际泛型滤子，旧要求族含这些实际递归关系所定义的成员见证集、下锥内成员集及包含/反例二分集，并对加入与固定条件不相容者的局部稠密扩展操作封闭。则
$$
\begin{aligned}
\tau^G\in\sigma^G&\iff\exists p\in G,\ p\Vdash\tau\in\sigma,\\
\tau^G\subseteq\sigma^G&\iff\exists p\in G,\ p\Vdash\tau\subseteq\sigma,\\
\tau^G=\sigma^G&\iff\exists p\in G,\ p\Vdash\tau=\sigma.
\end{aligned}
$$

证明：更换任一个名称为直接子名称严格减少排序秩对，故上述关系有实际良基递归定义，且迫使随条件加强而保持。局部稠密集加上与锥顶条件不相容者成为全局稠密集；含锥顶的滤子不能遇到后者，因而遇到原集合。成员关系由实际名称取值的成员见证、局部稠密成员见证以及较低秩对的等号双向推出。包含的正向用较低秩对的成员真值和下锥稠密；反向用全局稠密的“迫使包含或有一个被选中的子名称使任何加强都不迫使它属于另一名称”二分集；真实包含及较低秩成员真值排除第二类。最后用两个真实包含和滤子有向性合成迫使等号的条件，反向由集合外延性。按真实排序秩对良基归纳同时得到全部结论。

这是外部的真实 ZFSet 集合语义；给定的旧族包含/闭包假设对应原文由旧模型提供的局部事实，不声称已经机械编码旧模型的 ZFC 公理、推导内部可定义性或泛型存在、完整量词迫使、扩张模型 ZFC 与相对一致性。
