# #h-3d56e2a6fad41ea6 诱导滤过的伴随分次短正合性


本页登记《线性代数》中采用子空间与商空间诱导滤过的逐层正合命题。原章版本、行号与内容指纹见配套索引。

命题 #h-e63ec01dbbc8075e（诱导滤过的逐层短正合）：设 $V$ 为域上的有限维向量空间，$U\subseteq V$，$0=F_0V\subseteq\cdots\subseteq F_rV=V$。令 $a:U\hookrightarrow V$ 为包含映射，$b:V\to V/U$ 为商映射。在 $U$ 与 $V/U$ 上分别取诱导滤过 $F_iU=U\cap F_iV$ 和 $F_i(V/U)=b(F_iV)=(F_iV+U)/U$。对每个 $1\le i\le r$，序列
$$
0\longrightarrow F_iU/F_{i-1}U
\xrightarrow{\operatorname{gr}_i a} F_iV/F_{i-1}V
\xrightarrow{\operatorname{gr}_i b} F_i(V/U)/F_{i-1}(V/U)
\longrightarrow 0
$$
正合，其中两箭头分别把代表 $u$ 送到 $u$，把代表 $v$ 送到 $b(v)$。

证明：若 $u\in F_iU$ 在中间商中为零，则 $u\in F_{i-1}V$，故 $u\in F_{i-1}U$，所以左箭头单射。商映射在 $F_iV$ 上满到 $b(F_iV)$，故右箭头满射。若 $v\in F_iV$ 代表中间商中右箭头的核元，则 $b(v)\in b(F_{i-1}V)$。取 $w\in F_{i-1}V$ 使 $b(w)=b(v)$，则 $v-w\in U\cap F_iV$，且 $v-w$ 和 $v$ 在中间商中同类。反过来，由 $b(U)=0$，左箭头的像都在右箭头的核中。此证明对任何一对嵌套的切片 $F_{i-1}V\subseteq F_iV$ 都成立，包括两层相等的情形。
